import Patterns.AxisFlowWavePoly

/-!
# The marked recurrence without a derivative

Multiplying by the discriminant replaces a marked
polynomial by two ordinary ones. No square root or
division occurs in the identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_discriminant (S Z : ℂ) (r : ℕ) :
    (S^2+4*Z)*waveU S Z r = 2*r*waveF S Z (r+1)-((r:ℂ)+1)*S*waveF S Z r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [waveF,waveU]
  | one => simp [waveF,waveU] <;> ring
  | more j ih ih' =>
    have hh : (S^2+4*Z)*waveU S Z (j+2) =
        (S^2+4*Z)*waveF S Z (j+1) +
          S*((S^2+4*Z)*waveU S Z (j+1)) + Z*((S^2+4*Z)*waveU S Z j) := by
      rw [waveU_step]
      ring
    rw [hh,ih,ih',waveF_step S Z (j+1),waveF_step S Z j]
    push_cast
    ring

theorem wave_other (hs : S = A+B) (hz : Z = -(A*B)) (r : ℕ) :
    waveF S Z (r+1)-A*waveF S Z r = B^r := by
  induction r with
  | zero => simp [waveF]
  | succ j ih =>
    rw [pow_succ',← ih,waveF_step S Z j,hs,hz]
    ring

theorem wave_split (hs : S = A+B) (hz : Z = -(A*B)) (r : ℕ) :
    (A-B)*waveF S Z r = A^r-B^r := by
  have ht : S = B+A := hs.trans (add_comm _ _)
  have he : Z = -(B*A) := by rw [hz,mul_comm A B]
  rw [← wave_other ht he,← wave_other hs hz]
  ring

theorem wave_value_split (hs : S = A+B) (hz : Z = -(A*B)) (U : ℂ) (r : ℕ) :
    (A-B)*waveValue S Z U r = (A+U)*A^r-(B+U)*B^r := by
  rw [waveValue,mul_add,mul_left_comm (A-B) U,wave_split hs hz,wave_split hs hz,
    pow_succ',pow_succ']
  ring

end Patterns.Weighted.AxisFlow
