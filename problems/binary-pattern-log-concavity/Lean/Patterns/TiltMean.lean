import Patterns.TiltOutput

/-! A necessary condition without assumptions on curvature. Small
positive affine changes in either input force concavity of both
conditional means. Since these add to the total, they must be linear. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length Filter Topology

variable {m n k : ℕ} {a b f g : Coeffs}

def splitMean (f g : Coeffs) (k : ℕ) := convolve (moment f) g k / convolve f g k

private def ray (m : ℕ) (t : ℝ) (i : ℕ) := if i ≤ m then 1+t*i else 0

private theorem ray_row (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : Row m (ray m t) := by
  have hn (i : ℕ) : 0 ≤ ray m t i := by unfold ray; split <;> positivity
  refine ⟨hn,fun i h => if_neg h.not_ge,?_⟩
  intro i j d hij
  rcases le_or_gt (j+d) m with h|h
  · simp only [ray,if_pos h,if_pos (by omega : j ≤ m),if_pos (by omega : i ≤ m),
      if_pos (by omega : i+d ≤ m)]
    push_cast
    have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith only [mul_nonneg (sq_nonneg t)
      (mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) d))]
  · rw [show ray m t (j+d)=0 from if_neg h.not_ge,mul_zero]
    exact mul_nonneg (hn _) (hn _)

private theorem ray_mix (hf : Base m f) (hg : Base n g) (t : ℝ) (k : ℕ) :
    mix f g (ray m t) (ray n 0) k =
      convolve f g k + t * convolve (moment f) g k := by
  simp only [mix,convolve,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ m
  · by_cases h' : k-i ≤ n
    · simp only [Pi.mul_apply,ray,if_pos h,if_pos h',moment]
      ring
    · simp [hg.off _ (by omega : n < k-i)]
  · simp [moment,hf.off _ (by omega : m < i)]

private theorem first_order {l c u : ℝ}
    (h : ∀ t : ℝ, 0 < t → (1+t*l)*(1+t*u) ≤ (1+t*c)^2) :
    l+u ≤ 2*c := by
  let p (t : ℝ) := l+u+t*(l*u-c^2)
  have hc : Continuous p := continuous_const.add (continuous_id.mul continuous_const)
  have he : p 0 ≤ 2*c := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    unfold p
    linarith only [h _ ht]
  simpa only [p,zero_mul,add_zero] using he

private theorem concave (h : Closed m n f g) (hf : Base m f) (hg : Base n g)
    (hk : k+2 ≤ m+n) :
    splitMean f g k + splitMean f g (k+2) ≤ 2*splitMean f g (k+1) := by
  apply first_order
  intro t ht
  have hh (i : ℕ) (hi : i ≤ m+n) :
      (mix f g (ray m t) (ray n 0) / convolve f g) i = 1+t*splitMean f g i := by
    rw [Pi.div_apply,ray_mix hf hg,splitMean,add_div,div_self ((hf.conv hg).pos _ hi).ne',
      mul_div_assoc]
  have he := (h _ _ (ray_row _ ht.le) (ray_row _ le_rfl)).adj k
  rwa [hh k (by omega),hh (k+2) hk,hh (k+1) (by omega)] at he

theorem split_sum (hf : Base m f) (hg : Base n g) (hk : k ≤ m+n) :
    splitMean f g k + splitMean g f k = k := by
  have hp := (hf.conv hg).pos k hk
  have hh := congrFun (moment_product f g) k
  rw [Pi.add_apply,moment] at hh
  rw [splitMean,splitMean,Length.comm g f,Length.comm (moment g),← add_div,← hh,
    mul_div_cancel_right₀ _ hp.ne']

theorem Closed.affine (h : Closed m n f g) (hf : Base m f) (hg : Base n g)
    (hk : k+2 ≤ m+n) :
    splitMean f g k + splitMean f g (k+2) = 2*splitMean f g (k+1) := by
  have hv := concave h.swap hg hf (k := k) (by omega)
  have h₀ := split_sum hf hg (by omega : k ≤ m+n)
  have h₁ := split_sum hf hg (by omega : k+1 ≤ m+n)
  have h₂ := split_sum hf hg hk
  push_cast at h₁ h₂
  linarith only [h₀,h₁,h₂,hv,concave h hf hg hk]

theorem split_top (hf : Base m f) (hg : Base n g) :
    splitMean f g (m+n) = m := by
  have hh (x : Coeffs) (hx : ∀ i, m < i → x i=0) :
      convolve x g (m+n) = x m * g n := by
    unfold convolve
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)),show m+n-m=n by omega]
    intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · rw [hg.off _ (by omega : n < m+n-i),mul_zero]
    · rw [hx _ h,zero_mul]
  rw [splitMean,hh (moment f) (by intro i hi; simp [moment,hf.off i hi]),hh f hf.off,
    moment,mul_assoc,mul_div_cancel_right₀ _ (mul_pos (hf.pos m le_rfl) (hg.pos n le_rfl)).ne']

theorem Closed.split (h : Closed m n f g) (hf : Base m f) (hg : Base n g) (hk : k ≤ m+n) :
    ((m:ℝ)+n)*splitMean f g k = m*(k:ℝ) := by
  have he (i : ℕ) (hi : i ≤ m+n) : splitMean f g i = i*splitMean f g 1 := by
    induction i using Nat.twoStepInduction with
    | zero => simp [splitMean,convolve,moment]
    | one => simp
    | more i ih jh =>
      have hh := h.affine hf hg hi
      rw [ih (by omega),jh (by omega)] at hh
      push_cast at *
      linarith only [hh]
  have ht := he _ le_rfl
  rw [split_top hf hg] at ht
  push_cast at ht
  rw [he _ hk]
  linarith only [congrArg (fun x : ℝ => x*k) ht]

end Patterns.Relative
