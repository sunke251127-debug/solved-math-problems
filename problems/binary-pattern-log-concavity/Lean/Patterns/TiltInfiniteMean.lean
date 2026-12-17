import Patterns.TiltInfinite
import Patterns.TiltMean

/-! Conditional means for unbounded supports. A common geometric
tilt has no effect, whereas independent tilts may change the output
reference and will be tested by the first three moments. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length Filter Topology

variable {f g a b : Coeffs} {k : ℕ}

theorem GlobalClosed.swap (h : GlobalClosed f g) : GlobalClosed g f := by
  intro b a hb ha
  rw [mix_comm,Length.comm g f]
  exact h _ _ ha hb

private theorem ray_unbounded {t : ℝ} (ht : 0 ≤ t) :
    LogRow (fun i => 1+t*(i:ℝ)) := by
  have hp (i : ℕ) : 0 < 1+t*(i:ℝ) := by positivity
  refine ⟨fun i => (hp i).le,fun _ _ _ _ _ _ _ => hp _,?_⟩
  intro i
  push_cast
  linarith only [sq_nonneg t]

private theorem concave_mean (h : GlobalClosed f g) (hf : ∀ i, 0 < f i)
    (hg : ∀ i, 0 < g i) (k : ℕ) :
    splitMean f g k + splitMean f g (k+2) ≤ 2*splitMean f g (k+1) := by
  let l := splitMean f g k
  let c := splitMean f g (k+1)
  let u := splitMean f g (k+2)
  let Q (t : ℝ) := l+u+t*(l*u-c^2)
  have hq : Continuous Q := continuous_const.add (continuous_id.mul continuous_const)
  suffices Q 0 ≤ 2*c by simpa [Q,l,c,u] using this
  apply le_of_tendsto (hq.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let a (i : ℕ) := 1+t*(i:ℝ)
  have e (i : ℕ) : (mix f g a 1 / convolve f g) i = 1+t*splitMean f g i := by
    have he : mix f g a 1 i=convolve f g i + t*convolve (moment f) g i := by
      simp only [mix,mul_one,convolve,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [a,moment,Pi.mul_apply]
      ring
    rw [Pi.div_apply,he,splitMean,add_div,div_self (positive_conv hf hg i).ne',mul_div_assoc]
  have h₁ : LogRow 1 := by simpa using (geometric_row (zero_lt_one : (0:ℝ)<1))
  have hh := (h a 1 (ray_unbounded ht.le) h₁).adj k
  rw [e,e,e] at hh
  apply le_of_mul_le_mul_left _ ht
  unfold Q l u c
  linarith only [hh]

theorem GlobalClosed.mean (h : GlobalClosed f g) (hf : ∀ i, 0 < f i)
    (hg : ∀ i, 0 < g i) (k : ℕ) : splitMean f g k = k*splitMean f g 1 := by
  have hs (i : ℕ) : splitMean f g i+splitMean g f i=i := by
    have hh := congrFun (moment_product f g) i
    rw [Pi.add_apply,moment] at hh
    rw [splitMean,splitMean,Length.comm g f,Length.comm (moment g),← add_div,← hh,
      mul_div_cancel_right₀ _ (positive_conv hf hg _).ne']
  induction k using Nat.twoStepInduction with
  | zero => simp [splitMean,convolve,moment]
  | one => simp
  | more k ih jh =>
    have h₀ := hs k
    have h₁ := hs (k+1)
    have h₂ := hs (k+2)
    push_cast at h₁ h₂ jh ⊢
    linarith only [h₀,h₁,h₂,ih,jh,concave_mean h hf hg k,concave_mean h.swap hg hf k]

private theorem same_tilt_mix (f g a b : Coeffs) {t : ℝ} (ht : 0 < t) :
    mix (tip 1 t f) (tip 1 t g) a b / convolve (tip 1 t f) (tip 1 t g) =
      mix f g a b / convolve f g := by
  have he (u v : Coeffs) (k : ℕ) :
      convolve (tip 1 t u) (tip 1 t v) k=t^k*convolve u v k := by
    simpa [mix] using mix_tip 1 1 u v 1 1 t k
  have hu (u v : Coeffs) : tip 1 t u*v=tip 1 t (u*v) := by
    funext i
    simp [tip,mul_assoc]
  funext i
  rw [Pi.div_apply,Pi.div_apply,mix,hu,hu,he,he,mul_div_mul_left _ _ (pow_pos ht _).ne']
  rfl

theorem common_tilt (f g : Coeffs) {t : ℝ} (ht : 0 < t) :
    GlobalClosed (tip 1 t f) (tip 1 t g) ↔ GlobalClosed f g := by
  unfold GlobalClosed GlobalCompatible
  simp only [same_tilt_mix _ _ _ _ ht]

end Patterns.Relative
