import TideExample

/-! Every separating nonnegative scale needs a mark of at least four. All the survivors at this threshold are classified. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
def unsignedShort (s : Scale) : Prop :=
  s=(3,3,4) ∨ s=(4,4,1) ∨ s=(4,4,3)

instance (s : Scale) : Decidable (unsignedShort s) := by unfold unsignedShort;infer_instance

theorem small_box :
    ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, ∀ l ∈ List.range 5,
      Test (i,j,l) ↔ unsignedShort (i,j,l) := by decide +kernel

theorem peak_four {a b c : ℤ} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (u : a≤4) (v : b≤4) (w : c≤4) :
    Separates (a,b,c) ↔ unsignedShort (a,b,c) := by
  have e := small_box a.toNat (List.mem_range.mpr (by omega)) b.toNat
    (List.mem_range.mpr (by omega)) c.toNat (List.mem_range.mpr (by omega))
  rw [scale_test]
  simpa only [Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,Int.toNat_of_nonneg z] using e

theorem unsigned_bound {a b c : ℤ} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (p : Separates (a,b,c)) : 4≤max a (max b c) := by
  by_contra! w
  have h := (peak_four x y z (by omega) (by omega) (by omega)).mp p
  simp only [unsignedShort,Prod.mk.injEq] at h
  omega

end Shores.Grading

end Hex.Honey
