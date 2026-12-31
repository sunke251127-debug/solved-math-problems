import MeadowWorld
import PollenData0

/-! A clause is necessary when a specified pair has no distinguishing position outside it. For sufficiency assign one certified clause to every pair of different labels. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Meadow
open Panels Pollen Grow Grow.Saddle.Gauge
variable {A B : Finset Pt} {D E : World} {i j k m n : ℕ} {s t : Finset ℕ} {F C : Tests}

abbrev Row := ℕ × ℕ × List ℕ

def Sound (R : List Row) :=
  ∀ z ∈ R, z.1 ∈ cases32 ∧ z.2.1 ∈ cases32 ∧ category z.1≠category z.2.1 ∧
    ∀ p ∈ Round0.probes, series [] z.1 p.size ≠ series [] z.2.1 p.size → p.size ∈ z.2.2

instance (R : List Row) : Decidable (Sound R) := by unfold Sound;infer_instance

def Covers (F : Tests) :=
  ∀ i ∈ cases32, ∀ j ∈ cases32, category i ≠ category j →
    ∃ u ∈ F, ∀ x ∈ u, series [] i x ≠ series [] j x

instance (F : Tests) : Decidable (Covers F) := by unfold Covers;infer_instance

theorem meet_exact {R : List Row} (e : R.map (fun z => z.2.2)=F)
    (a : Sound R) (b : Covers F) (s : Finset ℕ) :
    recovers s ↔ Meets s F := by
  rw [exact_criterion]
  constructor
  · intro h u g
    rw [← e] at g
    obtain ⟨z,v,rfl⟩ := List.mem_map.mp g
    obtain ⟨l,w,n,r⟩ := a z v
    by_contra t
    refine n (h _ l _ w ?_)
    intro m q
    by_cases k : ∃ p ∈ Round0.probes, p.size=m
    · obtain ⟨p,f,rfl⟩ := k
      exact Classical.byContradiction (fun m => t ⟨_,r _ f m,q⟩)
    have y : ∀ i ∈ cases32, series [] i m=0 := Round0.table.silent _ k
    exact (y _ l).trans (y _ w).symm
  intro h i v j w u
  by_contra l
  obtain ⟨e,q,r⟩ := b _ v _ w l
  obtain ⟨x,m,k⟩ := h _ q
  exact r _ m (u _ k)

theorem shortest {P : Finset ℕ → Prop} {n : ℕ}
    (p : Matches P F C) (a : ∀ e ∈ C, n≤e.length) (s : Finset ℕ) :
    P s ∧ s.card≤n ↔ ∃ e ∈ C.filter (fun e => e.length==n), s=e.toFinset := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨e,r,t⟩ := p.chosen.mp v
    have l : e.toFinset ⊆ s := fun i m => t _ (List.mem_toFinset.mp m)
    have y := card_le_card l
    have z := List.toFinset_card_of_nodup (p.serves _ r).1
    have := a _ r
    exact ⟨e,List.mem_filter.mpr ⟨r,beq_iff_eq.mpr (by omega)⟩,
      (eq_of_subset_of_card_le l (by omega)).symm⟩
  rintro ⟨e,m,rfl⟩
  obtain ⟨v,h⟩ := List.mem_filter.mp m
  exact ⟨p.chosen.mpr ⟨e,v,fun _ r => List.mem_toFinset.mpr r⟩,by
    rw [List.toFinset_card_of_nodup (p.serves _ v).1,beq_iff_eq.mp h]⟩

end Books.Sections.Policy.Meadow
end Hex.Honey
