import TreeCube

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {F : Finset ι}
  {s x : ι → Bool} {D : Test ι} {i : ι} {a : Bool}

def force (s : ι → Bool) (i : ι) (a : Bool) := fun j => if j=i then a else s j

theorem extends_old (p : i ∈ F) (g : fits (F.erase i) (force s i a) x) :
    fits F s x := by
  intro j hj
  have ne : j≠i := fun e => hj (e.symm ▸ p)
  simpa [force,ne] using g j (fun h => hj (mem_erase.mp h).2)

theorem extends_new (g : fits (F.erase i) (force s i a) x) : x i=a := by
  simpa [force] using g i (notMem_erase _ _)

variable [Fintype ι] {w : ℕ}

theorem drop_one (b : cost D ≤ 2*Fintype.card ι+2+w) (m : w < F.card) (s : ι → Bool) :
    ∃ i ∈ F, ∃ a, steady D (F.erase i) (force s i a) := by
  have pick : steady D F s ∨ ∃ i ∈ F, ∃ a, ∀ z : State ι, z.1 i=a → ¬hit D z := by
    by_cases h : detects D
    · right
      have v := (cap_floor h).trans b
      have r : ∃ i ∈ F, i ∉ flexible D := by
        by_contra no
        have j : F ⊆ flexible D := fun i hi => Classical.byContradiction
          (fun p => no ⟨i,hi,p⟩)
        have d := card_le_card j
        omega
      obtain ⟨i,hi,k⟩ := r
      have z : ∃ a, (i,a) ∉ D.slots := by
        by_contra no
        exact k (mem_filter.mpr ⟨mem_univ _,
          Classical.byContradiction (fun e => no ⟨true,e⟩),
          Classical.byContradiction (fun e => no ⟨false,e⟩)⟩)
      obtain ⟨a,p⟩ := z
      obtain ⟨_,_,_,_,_,g⟩ := test_shape h
      refine ⟨i,hi,a,?_⟩
      intro y eq u
      rw [← eq] at p
      exact p ((g y u).2 i)
    exact constant_or_exclude h F s
  rcases pick with h|⟨i,j,a,v⟩
  · obtain ⟨i,j⟩ := card_pos.mp (by omega : 0 < F.card)
    exact ⟨i,j,false,fun z t u v => h z t (extends_old j u) (extends_old j v)⟩
  exact ⟨i,j,a,fun z t u r => iff_of_false (v z (extends_new u)) (v t (extends_new r))⟩

theorem keep_cube (A : Finset (Test ι)) (b : legal A (2*Fintype.card ι+2+w))
    (small : A.card+w ≤ Fintype.card ι) :
    ∃ F : Finset ι, ∃ s, F.card+A.card=Fintype.card ι ∧ ∀ D ∈ A, steady D F s := by
  induction A using Finset.induction_on with
  | empty => exact ⟨univ,fun _ => false,by simp,by simp⟩
  | @insert D A h ih =>
    rw [card_insert_of_notMem h] at small ⊢
    obtain ⟨F,s,r,g⟩ := ih (fun E t => b E (mem_insert_of_mem t)) (by omega)
    obtain ⟨i,p,a,k⟩ := drop_one (b D (mem_insert_self _ _))
      (F:=F) (by omega) s
    refine ⟨F.erase i,force s i a,by have e := card_erase_add_one p; omega,?_⟩
    intro E u
    rcases mem_insert.mp u with rfl|v
    · exact k
    exact fun z t x y => g E v z t (extends_old p x) (extends_old p y)

end Screening.TreeTests
