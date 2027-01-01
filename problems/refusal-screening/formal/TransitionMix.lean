import TransitionRoot

/-! The two error terms for rounding the mixed construction. -/
namespace Screening.Transition

noncomputable def f (t p k : ℝ) :=
  p^3/12-t*(2*p-t)^2/16-k*t^2*p/2

noncomputable def g (t p k c : ℝ) :=
  (2*p-t)^2/4+k*t^2/2+p*(t-p)/2-c*t*p/2

theorem rounding_interval {x t p : ℝ} (ht : 10 ≤ t) (hx : 2/3 ≤ x) (hy : x ≤ 17/25)
    (mn : -1/2 ≤ p-x*t) (mx : p-x*t ≤ 1/2) :
    3*t/5 ≤ p ∧ p ≤ 3*t/4 ∧ 2 ≤ t-p := by
  have u : 0 ≤ t := by linarith only [ht]
  have a := mul_le_mul_of_nonneg_right hx u
  have b := mul_le_mul_of_nonneg_right hy u
  refine ⟨?_,?_,?_⟩ <;> linarith only [ht,a,b,mn,mx]

theorem rounded_first {x t p : ℝ} (h : cubic x = 0)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (mn : -1/2 ≤ p-x*t) (mx : p-x*t ≤ 1/2) :
    -t/16 ≤ f t p ((1-x)^2/2) := by
  have a : f t p ((1-x)^2/2)=(p-x*t)^2*(p+2*x*t-3*t)/12 := by
    unfold f
    unfold cubic at h
    linarith only [congrArg (fun r : ℝ => t^3*r) h]
  rw [a]
  have b := mul_nonneg (sub_nonneg.mpr mn) (sub_nonneg.mpr mx)
  have c : 0 ≤ p+2*x*t := by linarith only [hp,mul_nonneg hx ht]
  linarith only [mul_nonneg b ht,mul_nonneg (sq_nonneg (p-x*t)) c]

theorem rounded_second {x t p c : ℝ} (ht : 0 ≤ t) (hx : 2/3 ≤ x) (hy : x ≤ 17/25)
    (eq : x*c = x^2-x+1/2+(1-x)^2/2)
    (mx : p-x*t ≤ 1/2) :
    -t/12 ≤ g t p ((1-x)^2/2) c := by
  obtain ⟨l,r⟩ := linear_range hx hy eq
  have a : g t p ((1-x)^2/2) c =
      (p-x*t)^2/2+t*(x-(1+c)/2)*(p-x*t) := by
    unfold g
    linarith only [congrArg (fun v : ℝ => t^2*v) eq]
  rw [a]
  have b : 0 ≤ (1+c)/2-x := by linarith only [l,hy]
  have d : (1+c)/2-x ≤ 1/6 := by linarith only [r,hx]
  have k := mul_le_mul_of_nonneg_left mx b
  linarith only [sq_nonneg (p-x*t),mul_le_mul_of_nonneg_left k ht,
    mul_le_mul_of_nonneg_left d ht]

theorem gain {t p c u v : ℝ} (ht : 10 ≤ t) (hp : 3*t/5 ≤ p)
    (hc : 2/5 ≤ c) (hu : -t/16 ≤ u) (hv : -t/12 ≤ v) :
    0 < 37*t/240-1 ∧
    37*t/240-1 ≤ u+v+(c*t-(t-p))/2+p-1-p/12-t/4 := by
  have k := mul_le_mul_of_nonneg_right hc (show 0 ≤ t by linarith only [ht])
  constructor <;> linarith only [ht,hp,k,hu,hv]

/-- Comparison after the occupancy count and parity remainders are supplied.
The variables r and w encode the two losses, with w the mean segment size. -/
theorem mixed_beats_split {x t p c C V F r w : ℝ} (hx : 2/3 ≤ x)
    (hy : x ≤ 17/25) (h : cubic x = 0) (ht : 10 ≤ t)
    (eq : x*c = x^2-x+1/2+(1-x)^2/2)
    (mn : -1/2 ≤ p-x*t) (mx : p-x*t ≤ 1/2)
    (top : C ≤ (1-x)^2/2*t^2+c*t-1)
    (hw : 2*w ≤ C-(t-p)) (hr : r ≤ t)
    (count : V = t+(t*C^2+(t-4)*p*(t-p))/4+p*(p^2-1)/12-r/4-(p-1)*(w-1/2))
    (split : F ≤ t+t*C^2/4+(t-4)*t^2/16) :
    0 < 37*t/240-1 ∧ 37*t/240-1 ≤ V-F := by
  have hp := (rounding_interval ht hx hy mn mx).1
  have hc := (linear_range hx hy eq).1
  have v : 0 ≤ t := by linarith only [ht]
  have l := rounded_first h v (by linarith only [hx])
    (by linarith only [ht,hp]) mn mx
  have m := rounded_second v hx hy eq mx
  obtain ⟨j,k⟩ := gain ht hp hc l m
  refine ⟨j,le_trans k ?_⟩
  have e : 2*w ≤ (1-x)^2/2*t^2+c*t-1-(t-p) := by linarith only [hw,top]
  have b := mul_le_mul_of_nonneg_left e (show 0 ≤ p-1 by linarith only [hp,ht])
  unfold f g
  linarith only [count,split,b,hr]

end Screening.Transition
