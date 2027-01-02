import SplitHighSlope

/-! Improved scale factors for leaf edges at B at least 32. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem factor_three (f : Frame t 3 B h w) (b : 32 ≤ B) :
    Scale (peak t 3) h B (25/18) := by
  apply frame_scale f _ (by norm_num)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℚ) < 18),sq]
  have z : t+2=B := by have := f.max;omega
  have k : 25*(B*B) ≤ peak t 3*18 := by
    nlinarith only [peak_eq t 3,b,z,congrArg (fun i : ℕ => i*i) z,
      Nat.mul_le_mul_left B b]
  exact_mod_cast k

theorem factor_big (f : Frame t c B h w) (b : 32 ≤ B) (hc : 4 ≤ c) :
    Scale (peak t c) h B (5/3) := by
  apply frame_scale f _ (by norm_num)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℚ) < 3),sq]
  suffices k : 5*(B*B) ≤ peak t c*3 by exact_mod_cast k
  have bt := f.max
  have side := f.side
  have h := peak_eq t c
  rcases (show c=4 ∨ c=5 ∨ 6 ≤ c by omega) with rfl|rfl|hi
  · have z : t+3=B := by omega
    nlinarith only [h,b,z,congrArg (fun i : ℕ => i*i) z,Nat.mul_le_mul_left B b]
  · have z : t+4=B := by omega
    nlinarith only [h,b,z,congrArg (fun i : ℕ => i*i) z,Nat.mul_le_mul_left B b]
  have t1 : 22 ≤ t := by omega
  have q : 12*t+8*c ≤ t*t := by nlinarith only [side,t1,Nat.mul_le_mul_left t t1]
  have g : 4*(B*B) ≤ 9*(t*t) := by
    have e : 2*B ≤ 3*t := by omega
    nlinarith only [Nat.mul_le_mul e e]
  have w := Nat.mul_le_mul_left (c-6) (show 3*t+2*c ≤ t*t by omega)
  have id : 2*peak t c + (c-2)*(3*t+2*c) = 2*(B*B) + (c-2)*(t*t) := by
    have z : c-2+2=c := by omega
    nlinarith only [h,bt,congrArg (fun i => i*i) bt,congrArg (fun i => i*(t*t)) z,
      congrArg (fun i => i*(3*t+2*c)) z]
  have z : c-6+4=c-2 := by omega
  nlinarith only [g,id,w,q,congrArg (fun i => i*(3*t+2*c)) z,
    congrArg (fun i => i*(t*t)) z]

end Screening.Split.High
