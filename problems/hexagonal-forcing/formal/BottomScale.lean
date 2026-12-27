import BottomRecover

/-! Exact conversion between excess differences and integer frequencies. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}

theorem clean_factor : 8*77*(1+q)*(1+τ) = 16*7623*τ*((1-τ)/2)*σ := by
  have h : (1-τ)*(1+τ)=1-q := by rw [← tau_sq];ring
  have e : (1+τ)^2=11*τ := by linarith only [tau_sq,tau_eq]
  apply mul_right_cancel₀ (show 1+τ≠0 by have := tau_pos;positivity)
  rw [tau_eq]
  calc
    _=8*77*(9*τ)*(1+τ)^2 := by ring
    _=16*7623*τ/2*(σ*(1-q)) := by rw [e,sigma_eq];ring
    _=_ := by rw [← h];ring

theorem compare_scale (a : W≠[]) (l : W.length=L.length) (s : W.sum=L.sum) (k : ℕ) :
    4^W.length*2^W.sum*(excess W-excess L)=
      16*7623*τ^(W.length+1)*((readout k W k:ℝ)-readout k L k) := by
  have b : L≠[] := by
    intro z
    apply a
    exact List.length_eq_zero_iff.mp (by rw [l,z];rfl)
  have h := bottom_transfer a k
  have g := bottom_transfer b k
  rw [← l,← s] at g
  unfold excess
  rw [← l,← sub_div]
  apply mul_left_cancel₀ (show 1+τ≠0 by have := tau_pos;positivity)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_eq_iff sigma_pos.ne').mpr
  rw [pow_succ τ]
  calc
    _=4^W.length*2^W.sum*(8*77*(1+q)*(1+τ))*
        (delta (walk ones W)-delta (walk ones L)) := by ring
    _=_ := by
      rw [clean_factor]
      linear_combination 16*7623*τ*σ*h - 16*7623*τ*σ*g

theorem compare_excess (a : W≠[]) (l : W.length=L.length) (s : W.sum=L.sum) (k : ℕ) :
    readout k W k≤readout k L k ↔ excess W≤excess L := by
  have p : 0<16*7623*τ^(W.length+1) := by have := tau_pos;positivity
  have z : (0:ℝ)<4^W.length*2^W.sum := by positivity
  have f {u v x : ℝ} (h : 0<x) : u≤v ↔ x*(u-v)≤0 := by
    rw [mul_sub,sub_nonpos,mul_le_mul_iff_right₀ h]
  rw [f z,compare_scale a l s k,← f p,Nat.cast_le]

theorem charge_pos (h : 0<d) : 0<charge d := by
  have v : (1:ℝ)<2^d := one_lt_pow₀ (by norm_num) h.ne'
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr v)

end
end Hex.Honey.Low
