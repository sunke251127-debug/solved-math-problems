import Patterns.ParityGap
import Patterns.CutoffLimit
import Mathlib.Data.Real.Sqrt

/-! A real length ratio is attained asymptotically by rounding the
first word length down. All limits are taken at fixed score. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

variable {x : ℝ}

def lengthAt (x : ℝ) (n : ℕ) := ⌊(n:ℝ)*x⌋₊

theorem length_large (hx : 0 < x) : Tendsto (lengthAt x) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx)

theorem length_ratio (hx : 0 < x) :
    Tendsto (fun n : ℕ => (lengthAt x n:ℝ)/n) atTop (𝓝 x) := by
  have hf : Tendsto (fun n : ℕ => (n:ℝ)*x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hx
  have h := (tendsto_nat_floor_div_atTop.comp hf).mul_const x
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [lengthAt,Function.comp_apply]
  field_simp

theorem one_limit (u : Bool) (k : ℕ) :
    Tendsto (fun n : ℕ => oneWord u n k/(n:ℝ)^(deg u k)) atTop (𝓝 (mass u k)) := by
  simpa only [oneWord,mass,Nat.sub_zero] using shifted_choose_leading 0 (deg u k)

theorem one_scaled (u : Bool) (k : ℕ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => oneWord u (lengthAt x n) k/(n:ℝ)^(deg u k))
      atTop (𝓝 (mass u k*x^(deg u k))) := by
  apply (((one_limit u k).comp (length_large hx)).mul ((length_ratio hx).pow (deg u k))).congr'
  filter_upwards [(length_large hx).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hm hn
  have hp : 0 < (lengthAt x n:ℝ) := by exact_mod_cast hm
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,div_pow]
  field_simp

def leading (u v : Bool) (x : ℝ) (k : ℕ) :=
  x^u.toNat*poly (mass u) (mass v) (x^2) k

theorem leading_pos (u v : Bool) (hx : 0 < x) (k : ℕ) : 0 < leading u v x k :=
  mul_pos (pow_pos hx _) (positive_conv
    (fun i => mul_pos (mass_pos u i) (pow_pos (pow_pos hx 2) _)) (mass_pos v) k)

theorem two_limit (u v : Bool) (hx : 0 < x) (k : ℕ) :
    Tendsto (fun n : ℕ => twoWords u v (lengthAt x n) n k/(n:ℝ)^(size u v k)) atTop
      (𝓝 (leading u v x k)) := by
  have he (f : ℕ → ℝ) (z : ℝ) :
      (∑ i ∈ range (k+1), f i) / z = ∑ i ∈ range (k+1), f i / z := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [twoWords,leading,poly,convolve,he,mul_sum]
  refine tendsto_finset_sum _ fun i hi => ?_
  have hv := mem_range.mp hi
  have h := (one_scaled u i hx).mul (one_limit v (k-i))
  rw [show mass u i*x^(deg u i)*mass v (k-i) =
      x^u.toNat*(mass u i*(x^2)^i*mass v (k-i)) by rw [deg,pow_add,pow_mul]; ring] at h
  have he : size u v k = deg u i + deg v (k-i) := by unfold size deg; omega
  simpa only [he,pow_add,div_mul_div_comm] using h

theorem support_large (u v : Bool) (hx : 0 < x) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < twoWords u v (lengthAt x n) n k := by
  filter_upwards [(two_limit u v hx k).eventually_const_lt (leading_pos _ _ hx k)]
    with n hn
  rw [div_eq_mul_inv] at hn
  exact pos_of_mul_pos_left hn (by positivity)

theorem ratio_limit (u v : Bool) (hx : 0 < x) (k : ℕ) :
    Tendsto (fun n : ℕ => Relative.ratio (twoWords u v (lengthAt x n) n) k)
      atTop (𝓝 (Relative.ratio (leading u v x) k)) := by
  have h := ((two_limit u v hx k).mul (two_limit u v hx (k+2))).div
    ((two_limit u v hx (k+1)).pow 2) (pow_pos (leading_pos u v hx _) _).ne'
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Relative.ratio,div_mul_div_comm,div_pow,← pow_add,← pow_mul,
    show size u v k+size u v (k+2)=size u v (k+1)*2 by unfold size; omega]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- Sharp equivalence between a positive finite bound and the full tilt test. -/
theorem tight_iff (u v : Bool) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ n m, 1 ≤ n → 1 ≤ m → 0 < twoWords u v n m (k+1) →
      Relative.ratio (twoWords u v n m) k < r) ↔ Test (mass u) (mass v) k r := by
  constructor
  · intro h t ht
    let x := Real.sqrt t
    have hx : 0 < x := Real.sqrt_pos.mpr ht
    have he : Relative.ratio (leading u v x) k ≤ r := by
      apply le_of_tendsto (ratio_limit u v hx k)
      filter_upwards [(length_large hx).eventually (eventually_ge_atTop 1),
        eventually_ge_atTop 1,support_large u v hx (k+1)] with m hn hm hc using
          (h _ _ hn hm hc).le
    rw [Relative.ratio,div_le_iff₀ (pow_pos (leading_pos _ _ hx _) _)] at he
    simp only [leading,show x^2=t from Real.sq_sqrt ht.le] at he
    apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hx u.toNat) 2)
    linarith only [he]
  · intro ht n m hn hm hc
    exact (div_lt_iff₀ (pow_pos hc 2)).mpr (word_strict hn hm hr ht hc)

end Patterns.Parity
