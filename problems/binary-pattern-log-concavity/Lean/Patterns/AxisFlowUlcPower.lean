import Patterns.AxisFlowUlcLead

/-!
# Powers of the bounded factor and the marked row

For marked counts, the common extra shift clears the possible
negative exponent. A length of zero is retained explicitly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitPower (p : ℕ) : ℕ → Coeffs
  | 0 => Conv.point
  | q+1 => gate p ⊛ hitPower p q

theorem power_base (hp : 1 ≤ p) (q : ℕ) : HitBase (hitPower p q) := by
  induction q with
  | zero =>
    have he : Conv.point = gate 1 := by
      funext i
      simp [Conv.point,gate,Nat.lt_one_iff]
    rw [hitPower,he]
    exact gate_base le_rfl
  | succ q ih => exact (gate_base hp).product ih

theorem power_pile (p s q : ℕ) : hitPile (hitPower p q) s = boxes p s q := by
  induction q with
  | zero =>
    rw [hitPile,hitPower,Length.comm,convolve_point] <;> rfl
  | succ q ih =>
    rw [hitPower,hitPile,Length.assoc,← hitPile,ih] <;> rfl

def hitBlend (p s q : ℕ) (x : ℝ) : Coeffs :=
  x • boxes p s q + prior (boxes p s (q+1))

theorem blend_eval (p s q : ℕ) (x : ℝ) (t : ℕ) :
    hitBlend p s q x t = x*boxes p s q t + prior (boxes p s (q+1)) t := by
  simp [hitBlend]

theorem blend_pos (hp : 1 ≤ p) (hx : 0 < x) (s q t : ℕ) :
    0 < hitBlend p s q x t := by
  rw [blend_eval]
  exact add_pos_of_pos_of_nonneg (mul_pos hx (boxes_pos hp _ _ _)) (prior_nn (boxes_nn _ _ _) _)

theorem blend_pile (p s q : ℕ) (x : ℝ) :
    hitPile (hitLead p x ⊛ hitPower p q) s = hitBlend p s q x := by
  have he : hitLead p x = x • Conv.point + prior (gate p) := by
    funext i
    cases i <;> simp [hitLead,Conv.point,prior]
  rw [hitPile,Length.assoc,← hitPile,power_pile,he,Length.add_left,hit_scale,
    Length.comm Conv.point,convolve_point,prior_left,hitBlend] <;> rfl

theorem blend_gate (p s q : ℕ) (x : ℝ) :
    gate p ⊛ hitBlend p s q x = hitBlend p s (q+1) x := by
  simp only [hitBlend,hit_distrib,prior_right] <;> rfl

end Patterns.Weighted.AxisFlow
