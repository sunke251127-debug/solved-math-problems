import Upper
import Lower
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Screening
namespace Rows
abbrev Students (r t : ℕ) := Fin (r+1) × Fin (t+1)
variable {r t b : ℕ}
def path (t : ℕ) (a : Fin (r+1)) : List (Students r t) :=
  (List.finRange (t+1)).map (fun j => (a,j))

def row (i : Students r t) : Finset (Students r t) :=
  Finset.univ.image (fun j => (i.1,j))
def target (r t : ℕ) : Goal (Students r t) :=
  fun F p => (∃ a, p = path t a) ∧ Clear F p

theorem mem_row (i j : Students r t) : j ∈ row i ↔ j.1 = i.1 := by
  rcases j with ⟨a,b⟩
  simp [row,eq_comm]

theorem mem_path (a : Fin (r+1)) (i : Students r t) : i ∈ path t a ↔ i.1 = a := by
  rcases i with ⟨c,b⟩
  simp [path,eq_comm]

def disjointBlocks (r t : ℕ) : Blocks (target r t) t where
  part := row
  self := fun i => (mem_row i i).2 rfl
  same := by
    intro i j h
    ext k
    rw [mem_row,mem_row,(mem_row i j).1 h]
  size := by
    intro i
    unfold row
    rw [Finset.card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).2)]
    simp
  start := by
    rintro F ⟨⟨a,e⟩,_⟩
    have h := congrArg List.length e
    simp [path] at h
  forced := by
    rintro F i u ⟨⟨a,e⟩,clear⟩ j hj
    apply clear
    have hi : i ∈ path t a := by rw [←e]; simp
    rw [e,mem_path,(mem_row i j).1 hj]
    exact (mem_path _ _).1 hi

theorem cert (r t : ℕ) : Certificates (target r t) r t := by
  intro F le
  have less : (F.image Prod.fst).card < (Finset.univ : Finset (Fin (r+1))).card := by
    have := Finset.card_image_le (s := F) (f := Prod.fst)
    rw [Finset.card_fin]; omega
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  have clear : Clear F (path t a) := by
    intro i hi hf
    exact ha (Finset.mem_image.mpr ⟨i,hf,(mem_path _ _).1 hi⟩)
  have len : (path t a).length = t+1 := by simp [path]
  cases h : path t a with
  | nil => simp [h] at len
  | cons i q =>
      rw [h] at clear len
      refine ⟨i,q,[],by simpa using le_of_eq len,clear,?_,?_⟩
      · intro B hb _
        rw [List.append_nil]
        exact ⟨⟨a,h.symm⟩,hb⟩
      · intro B _ u j w e
        simp at e

theorem sharp (r t b : ℕ) :
    Win (target r t) (Budget (Students r t) r) [] b ↔ r*t ≤ b := by
  exact ⟨adaptiveLower (disjointBlocks r t), fun hb => (adaptiveUpper (cert r t)).mono hb⟩
end Rows
end Screening
