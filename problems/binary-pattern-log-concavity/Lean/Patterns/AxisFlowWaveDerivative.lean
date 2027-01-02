import Patterns.AxisFlowWaveRoots

/-!
# Splitting a marked polynomial at two distinct roots

The term linear in the exponent is separated
from the derivative of the denominator. The
identity does not divide by either root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem waveU_pair (hs : S = A+B) (hz : Z = -(A*B)) (h : A ≠ B) (r : ℕ) :
    (A-B)*waveU S Z r =
      (r/(A-B)-S/(A-B)^2)*A^r-(-((r:ℂ)/(A-B))-S/(A-B)^2)*B^r := by
  have hd := sub_ne_zero.mpr h
  have he : (A-B)^2*((A-B)*waveU S Z r) =
      (r*(A-B)-S)*A^r-(-((r:ℂ)*(A-B))-S)*B^r := by
    rw [mul_left_comm, waveU_split hs hz,mul_add,mul_left_comm (A-B) (_-S),wave_split hs hz]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [he]
  field_simp <;> ring

def waveFactor (S D A U : ℂ) (r : ℕ) :=
  (r/D-S/D^2)*(A+U)+A/D

theorem wave_mark_pair (hs : S = A+B) (hz : Z = -(A*B)) (h : A ≠ B) (U : ℂ) (r : ℕ) :
    (A-B)*waveMark S Z U r =
      waveFactor S (A-B) A U r*A^r-waveFactor S (B-A) B U r*B^r := by
  rw [waveMark,mul_add,mul_left_comm (A-B) U,
    waveU_pair hs hz h,waveU_pair hs hz h,pow_succ' A r,pow_succ' B r,
    waveFactor,waveFactor,show B-A = -(A-B) by ring]
  push_cast
  simp only [div_neg,neg_sq,div_eq_mul_inv,inv_neg]
  ring

end Patterns.Weighted.AxisFlow
