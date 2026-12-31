import TideExample

/-! Among nonnegative marks, only (1,1,6) has increment at most twenty and separates all attainable profiles. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
theorem small_charge :
    ∀ a ∈ List.range 4, ∀ b ∈ List.range (11-3*a), ∀ c ∈ List.range (11-3*a-b),
      Test (a,b,c) → ((a:ℤ),(b:ℤ),(c:ℤ))=(1,1,6) := by decide +kernel

theorem unsigned_step {a b c : ℤ} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (p : Separates (a,b,c)) (l : pitch (a,b,c)≤20) : (a,b,c)=(1,1,6) := by
  simp only [pitch,dot] at l
  have h := small_charge a.toNat (List.mem_range.mpr (by omega)) b.toNat
    (List.mem_range.mpr (by omega)) c.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,Int.toNat_of_nonneg z] at h
  exact h (complete p)

theorem unique_increment {a b c : ℤ} (x : 0≤a) (y : 0≤b) (z : 0≤c) :
    Separates (a,b,c) ∧ pitch (a,b,c)≤20 ↔ (a,b,c)=(1,1,6) := by
  refine ⟨fun p => unsigned_step x y z p.1 p.2,?_⟩
  intro h
  rw [h]
  exact ⟨fast,by decide⟩

end Shores.Grading

end Hex.Honey
