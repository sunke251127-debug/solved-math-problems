import Patterns.TiltMean

/-! Rigidity of the input references. On normalizing the constant
coefficients to one their opposite convolution powers are identical. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

local infixr:67 " ⊛ " => convolve
variable {m n : ℕ} {f g : Coeffs}

private theorem off_moment (hf : Base m f) (hg : Base n g) {k : ℕ} (hk : m+n < k) :
    (moment f ⊛ g) k = 0 := by
  unfold convolve
  apply sum_eq_zero
  intro i _
  rcases le_or_gt i m with h|h
  · simp [hg.off _ (by omega : n < k-i)]
  · simp [moment,hf.off i h]

theorem Closed.balance (h : Closed m n f g) (hf : Base m f) (hg : Base n g) :
    (n:ℝ) • (moment f ⊛ g) = (m:ℝ) • (f ⊛ moment g) := by
  funext k
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases hk : k ≤ m+n
  · have hm := h.split hf hg hk
    have hp := (hf.conv hg).pos _ hk
    have he := congrFun (moment_product f g) k
    rw [Pi.add_apply,moment] at he
    rw [splitMean,← mul_div_assoc,div_eq_iff hp.ne'] at hm
    linarith only [hm,congrArg (fun x : ℝ => (m:ℝ)*x) he]
  · rw [Length.comm f (moment g),off_moment hf hg (by omega : m+n < k),
      off_moment hg hf (by omega : n+m < k),mul_zero,mul_zero]

private theorem scale_zero (f : Coeffs) (m : ℕ) : parts f m 0 = f 0 ^ m := by
  induction m with
  | zero => simp [parts]
  | succ m ih => simp [parts,convolve,ih,pow_succ,mul_comm]

private theorem partial_eq (h : moment f ⊛ g = f ⊛ moment g)
    (hg : g 0 ≠ 0) (k : ℕ) : g 0 * f k = f 0 * g k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k=0
    · rw [h0,mul_comm]
    have hp : (k:ℝ) ≠ 0 := by exact_mod_cast h0
    let V (a : Coeffs) (i : ℕ) := moment a i*g (k-i)-a i*moment g (k-i)
    have hz (a : Coeffs) (ha : moment a ⊛ g = a ⊛ moment g) :
        (∑ i ∈ range k, V a i) + k*a k*g 0 = 0 := by
      have hv := congrFun ha k
      rw [← sub_eq_zero,convolve,convolve,← sum_sub_distrib,sum_range_succ] at hv
      simpa only [V,Nat.sub_self,moment,Nat.cast_zero,zero_mul,mul_zero,sub_zero] using hv
    have hsum : g 0 * ∑ i ∈ range k, V f i = f 0 * ∑ i ∈ range k, V g i := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      unfold V moment
      have hh := ih i (mem_range.mp hi)
      linarith only [congrArg (fun x => x*((i:ℝ)*g (k-i)-((k-i:ℕ):ℝ)*g (k-i))) hh]
    apply mul_left_cancel₀ (mul_ne_zero hp hg)
    linarith only [hsum,congrArg (fun x : ℝ => g 0*x) (hz f h),
      congrArg (fun x : ℝ => f 0*x) (hz g (Length.comm _ _))]

private theorem cross_4 (x y u v : Coeffs) :
    (x ⊛ u) ⊛ (y ⊛ v) = (x ⊛ y) ⊛ (u ⊛ v) := by
  rw [Length.assoc,Length.assoc,Length.swap u y v]

/-- In polynomial language, G(0)^m F(X)^n = F(0)^n G(X)^m. -/
theorem Closed.powers (h : Closed m n f g) (hf : Base m f) (hg : Base n g)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    g 0 ^ m * parts f n k = f 0 ^ n * parts g m k := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      have hh := h.balance hf hg
      push_cast at hh
      have he : moment (parts f (n+1)) ⊛ parts g (m+1) =
          parts f (n+1) ⊛ moment (parts g (m+1)) := by
        rw [(power_rules _ _).1,(power_rules _ _).1,Length.comm _ (_ • _),
          scale_product,scale_product,show parts g (m+1) = g ⊛ parts g m by rfl,
          show parts f (n+1) = f ⊛ parts f n by rfl,cross_4,cross_4 (moment g),
          Length.comm (moment g) f,Length.comm (parts g m) (parts f n),
          ← scale_product,hh,scale_product]
      rw [← scale_zero,← scale_zero]
      exact partial_eq he (by rw [scale_zero]; exact (pow_pos (hg.pos 0 (by omega)) _).ne') k

/-- For equal capacities even distinct exponential tilts of one reference
are incompatible unless the tilt is constant. -/
theorem Closed.same (h : Closed m m f g) (hf : Base m f) (hg : Base m g)
    (hm : 0 < m) (k : ℕ) : g 0 * f k = f 0 * g k := by
  have he : moment f ⊛ g = f ⊛ moment g := by
    funext i
    exact mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity) (congrFun (h.balance hf hg) i)
  exact partial_eq he (hg.pos 0 (by omega)).ne' k

end Patterns.Relative
