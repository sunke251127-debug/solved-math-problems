import AsterNine
import TrioRead

/-! The four rows attaining the sharp bound of three sides of size 20 or 24 are exactly a two-by-two table. Among them the numbers of seven- and twenty-cell sides are binary. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 14000000

namespace Books.Trio
open World Sections Shores Grow.Saddle.Gauge
variable {A : Finset Pt}

/-- Maximize the number of detached sides whose size is either 20 or 24. -/
def Many (A : Finset Pt) := Optimal A 10 ∧ (read A 24).card+(read A 20).card=3

def Bin (b d : ℕ) (A : Finset Pt) :=
  Many A ∧ (read A 20).card=b ∧ (read A 7).card=d

def label (b d : ℕ) := 15+2*b+6*d

theorem four_test (v : Capsule) (e : v ∈ album) :
    (v.2.2.count 24+v.2.2.count 20=3 →
      v.2.2.count 20≤1 ∧ v.2.2.count 7≤1 ∧ v.2.2.count 2+v.2.2.count 7=17) ∧
    ∀ b ∈ [0,1], ∀ d ∈ [0,1],
      (v.2.2.count 24+v.2.2.count 20=3 ∧ v.2.2.count 20=b ∧ v.2.2.count 7=d ↔
       v.1=sheet (label b d)) := by
  revert v
  decide +kernel

theorem four_read (a : Optimal A 10) :
    (Many A → (read A 20).card≤1 ∧ (read A 7).card≤1 ∧
       (read A 2).card+(read A 7).card=17) ∧
    ∀ b ∈ [0,1], ∀ d ∈ [0,1], (Bin b d A ↔ OfTree (label b d) A) := by
  obtain ⟨M,h⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,h⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  obtain ⟨l,r⟩ := four_test u w
  constructor
  · intro z
    have c := z.2
    rw [f,f] at c
    rw [f,f,f]
    exact l c
  intro b h d j
  have s := r b h d j
  simp only [Bin,Many,a,true_and,f]
  exact s.trans ⟨fun y => (show Exhibits A (sheet (label b d)) from y ▸ g),
      fun z => unique_frame g z (Congruent.refl _)⟩

theorem bin_iff {b d : ℕ} (i : b ∈ [0,1]) (j : d ∈ [0,1]) :
    Bin b d A ↔ OfTree (label b d) A :=
  ⟨fun h => ((four_read h.1.1).2 _ i _ j).mp h,fun h => ((four_read h.1).2 _ i _ j).mpr h⟩

theorem in_pair {n : ℕ} (h : n≤1) : n ∈ [0,1] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem maximal_iff : Many A ↔ OfTree 15 A ∨ OfTree 17 A ∨ OfTree 21 A ∨ OfTree 23 A := by
  have a : Bin 0 0 A ↔ OfTree 15 A := bin_iff (by decide) (by decide)
  have b : Bin 1 0 A ↔ OfTree 17 A := bin_iff (by decide) (by decide)
  have c : Bin 0 1 A ↔ OfTree 21 A := bin_iff (by decide) (by decide)
  have d : Bin 1 1 A ↔ OfTree 23 A := bin_iff (by decide) (by decide)
  rw [← a,← b,← c,← d]
  constructor
  · intro h
    obtain ⟨x,y,_⟩ := (four_read h.1).1 h
    have q := in_pair x
    have r := in_pair y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q r
    rcases q with q|q <;> rcases r with r|r
    · exact .inl ⟨h,q,r⟩
    · exact .inr (.inr (.inl ⟨h,q,r⟩))
    · exact .inr (.inl ⟨h,q,r⟩)
    exact .inr (.inr (.inr ⟨h,q,r⟩))
  rintro (h|h|h|h) <;> exact h.1

end Books.Trio
end Hex.Honey
