import TrellisTypes

/-! Two probes of the positive difference table. Indices outside the finite support carry no information. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

def keys : Finset ℕ := {27,40,49,57,62,70,79}

def readout (i : Fin 5) (x : ℕ) := (list i).count x

def cut (x : ℕ) : ℕ := if x ∈ keys then x else 0

theorem leaves : ∀ i : Fin 5, ∀ m ∈ list i, m ∈ keys := by decide +kernel

theorem blank (e : x ∉ keys) : readout i x=0 :=
  Multiset.count_eq_zero.mpr (fun p => e (leaves i x p))

theorem clipped (i : Fin 5) (x : ℕ) : readout i (cut x)=readout i x := by
  unfold cut
  split
  · rfl
  next h => rw [blank h,blank (by decide : 0 ∉ keys)]

theorem range_cut (x : ℕ) : cut x ∈ insert 0 keys := by
  unfold cut
  split
  · exact mem_insert_of_mem ‹x ∈ keys›
  exact mem_insert_self _ _

theorem clipped_iff (e : z ∈ keys) : cut x=z ↔ x=z := by
  have ne : z≠0 := by rintro rfl;exact (show 0 ∉ keys by decide) e
  unfold cut
  split
  · rfl
  next p => simp [Ne.symm ne,show x≠z from fun f => p (f.symm ▸ e)]

def Separates (x y : ℕ) := ∀ i j : Fin 5,
  readout i x=readout j x → readout i y=readout j y → i=j

instance (x y : ℕ) : Decidable (Separates x y) := by
  unfold Separates
  infer_instance

def pair (x y : ℕ) := (x=49 ∧ (y=62 ∨ y=79)) ∨ (y=49 ∧ (x=62 ∨ x=79))

instance (x y : ℕ) : Decidable (pair x y) := by unfold pair;infer_instance

theorem charts : ∀ x ∈ insert 0 keys, ∀ y ∈ insert 0 keys,
    Separates x y ↔ pair x y := by decide +kernel

theorem pairs : Separates x y ↔ pair x y := by
  have h := charts (cut x) (range_cut x) (cut y) (range_cut y)
  simp only [Separates,clipped,pair,clipped_iff (by decide : 49 ∈ keys),
    clipped_iff (by decide : 62 ∈ keys),clipped_iff (by decide : 79 ∈ keys)] at h
  exact h

theorem not_one (x : ℕ) : ¬Separates x x := by
  rw [pairs]
  unfold pair
  omega

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
