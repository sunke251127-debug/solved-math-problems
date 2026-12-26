import Patterns.AxisShape

/-!
# Return points count the gaps of a closed set

A return is a point of the set preceded by a nonempty open interval
in its complement. This definition includes a singleton component.
It does not presuppose any finiteness of the number of components.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Axis Set

def returns (S : Set ℝ) := {t ∈ S | ∃ a, 0 ≤ a ∧ a < t ∧ Ioo a t ⊆ Sᶜ}

variable {S : Set ℝ} {t u a b : ℝ}

theorem return_of_gap (hs : IsClosed S) (ha : 0 ≤ a) (hx : a ∉ S) (hab : a < b)
    (hb : b ∈ S) : ∃ t ∈ returns S, a < t ∧ t ≤ b := by
  have hc := hs.inter (isClosed_Ici (a:=a))
  have hh : IsLeast (S ∩ Ici a) (sInf (S ∩ Ici a)) :=
    hc.isLeast_csInf ⟨b,hb,hab.le⟩ ⟨a,fun _ h => h.2⟩
  have hl := (show a ≤ sInf (S ∩ Ici a) from hh.1.2).lt_of_ne
    (fun he => hx (he.symm ▸ hh.1.1))
  refine ⟨_,⟨hh.1.1,a,ha,hl,?_⟩,hl,hh.2 ⟨hb,hab.le⟩⟩
  intro x hx' h
  exact hx'.2.not_ge (hh.2 ⟨h,hx'.1.le⟩)

theorem alternate_of_returns (ht : t ∈ returns S) (hu : u ∈ returns S)
    (h : t < u) : Alternates S := by
  obtain ⟨ht,a,ha,hl,hg⟩ := ht
  obtain ⟨hu,b,_,hb,hh⟩ := hu
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt h hb)
  exact ⟨x,t,y,u,ha.trans hx.le,hx',(max_lt_iff.mp hy).1,hy',
    hg ⟨hx,hx'⟩,ht,hh ⟨(max_lt_iff.mp hy).2,hy'⟩,hu⟩

theorem returns_iff (hs : IsClosed S) (hn : S ⊆ Ici 0) (h1 : Icc 0 1 ⊆ S) :
    AtMostTwo S ↔ (returns S).Subsingleton := by
  rw [shape_iff hs hn h1]
  constructor
  · intro h t ht u hu
    rcases lt_trichotomy t u with hl|he|hl
    · exact (h (alternate_of_returns ht hu hl)).elim
    · exact he
    exact (h (alternate_of_returns hu ht hl)).elim
  rintro h ⟨a,b,c,d,ha,hab,hbc,hcd,hx,hb,hy,hd⟩
  obtain ⟨t,ht,_,h₁⟩ := return_of_gap hs ha hx hab hb
  obtain ⟨u,hu,h₂,_⟩ := return_of_gap hs (ha.trans (hab.trans hbc).le) hy hcd hd
  exact ((h₁.trans_lt hbc).trans h₂).ne (h ht hu)

theorem initial_iff (hs : IsClosed S) (hn : S ⊆ Ici 0) (h1 : Icc 0 1 ⊆ S) :
    Initial S ↔ returns S = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,a,ha,hl,hg⟩
    obtain ⟨x,hx,hx'⟩ := exists_between hl
    exact hg ⟨hx,hx'⟩ (h.down (ha.trans hx.le) hx'.le ht)
  intro h
  apply initial_of_down hs hn (h1 ⟨zero_le_one,le_rfl⟩)
  intro a b ha hl hb
  rcases hl.eq_or_lt with rfl|hl
  · exact hb
  by_contra hx
  obtain ⟨t,ht,_⟩ := return_of_gap hs ha hx hl hb
  rw [h] at ht
  exact ht

end Patterns.Weighted.LocalAxis
