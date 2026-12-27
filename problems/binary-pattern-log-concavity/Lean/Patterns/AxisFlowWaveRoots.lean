import Patterns.AxisFlowWaveIdentity

/-!
# Isolating the second characteristic root

The leading term in the ordinary-step mark grows
linearly in the index. Subtracting it leaves a
boundary correction and powers of just one root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem waveU_split (hs : S = A+B) (hz : Z = -(A*B)) (r : ℕ) :
    (A-B)^2*waveU S Z r = (r*(A-B)-S)*waveF S Z r+2*r*B^r := by
  have hd : (A-B)^2 = S^2+4*Z := by rw [hs,hz]; ring
  rw [hd,wave_discriminant,← wave_other hs hz,hs]
  ring

theorem wave_mark_split (hs : S = A+B) (hz : Z = -(A*B)) (U : ℂ) (r : ℕ) :
    (A-B)^2*waveMark S Z U r =
      (r*(A-B)-S)*waveValue S Z U r+(A-B)*waveF S Z (r+1)+
        2*((r+1:ℂ)*B+U*r)*B^r := by
  rw [waveMark,waveValue,mul_add,mul_left_comm ((A-B)^2) U,
    waveU_split hs hz,waveU_split hs hz,pow_succ' B r]
  push_cast
  ring

theorem wave_mark_reduce (hs : S = A+B) (hz : Z = -(A*B)) (h : A ≠ B) (U : ℂ) (r : ℕ) :
    waveMark S Z U r = r/(A-B)*waveValue S Z U r+
      (waveF S Z (r+1)/(A-B)-S/(A-B)^2*waveValue S Z U r+
        2*((r+1:ℂ)*B+U*r)*B^r/(A-B)^2) := by
  have hd := sub_ne_zero.mpr h
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [wave_mark_split hs hz]
  field_simp <;> ring

theorem wave_repeated (A : ℂ) (r : ℕ) :
    waveF (A+A) (-(A*A)) (r+1) = (r+1:ℂ)*A^r := by
  induction r with
  | zero => simp [waveF]
  | succ j ih =>
    have hh := wave_other (rfl : A+A=A+A) (rfl : -(A*A) = -(A*A)) (j+1)
    rw [ih] at hh
    rw [← sub_add_cancel (waveF (A+A) (-(A*A)) (j+1+1)) (A*((j+1:ℂ)*A^j)),hh,pow_succ]
    push_cast
    ring

end Patterns.Weighted.AxisFlow
