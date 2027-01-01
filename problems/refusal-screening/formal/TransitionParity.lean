import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Aggregating the local charges, including the allowance for parity. -/
namespace Screening.Transition

theorem weight_budget {a b g L W : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ L) (hg : 0 ≤ g)
    (w : 2*g*W = g*(a+b)+a*b) : 2*g*W ≤ L*(g+L) := by
  have e : a*b ≤ L*L := mul_le_mul (by linarith only [hb,h])
      (by linarith only [ha,h]) hb (by linarith only [ha,hb,h])
  linarith only [w,e,mul_le_mul_of_nonneg_left h hg]

theorem changes {t P M D W : ℝ} (h : 6 ≤ t) (deg : D ≤ t*M)
    (budget : D+4*W ≤ t*P) :
    t*(-M+D/4)+(t-6)*W ≤ t*((t-4)*P/4-(P-M)/2) := by
  linarith only [deg,mul_le_mul_of_nonneg_left budget (sub_nonneg.mpr h)]

theorem active_cost {g L v d c y C : ℝ} (hv : v ≤ g)
    (hd : d ≤ L) (count : 2*(c+v) = C-d+2*y) (hg : 0 ≤ g) :
    g*(C-L-3*g) - y^2 ≤ g*2*c := by
  linarith only [mul_le_mul_of_nonneg_left hd hg,mul_le_mul_of_nonneg_left hv hg,
    congrArg (fun x : ℝ => g*x) count,sq_nonneg (g+y)]

theorem squares {g : ℝ} (h : 2 ≤ g) :
    g*g^2+(g-1)*(g+2) ≤ (g+2)*g^2 := by
  linarith only [sq_nonneg (g-1),h]

theorem positive_side {t g : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g)
    (h : 2*g ≤ t) : (g^2+7*g*t-5*t^2)/24-t ≤ 0 := by
  linarith only [mul_le_mul_of_nonneg_right h hg,mul_le_mul_of_nonneg_right h ht,
    ht,sq_nonneg t]

theorem constants {t g C : ℝ} (h : g ≤ t) (ht : 0 ≤ t)
    (hc : 5*t^2/24+8*t ≤ C) :
    g^2/3+7*g*(t-g)/24+4*(t-g)+25*g/6-C ≤ (g^2+7*g*t-5*t^2)/24-t := by
  linarith only [h,ht,hc]

theorem band_compare {t g : ℝ} (h : 6 ≤ t) (lower : t ≤ 2*g) (higher : g ≤ t) :
    (t-4)*g*(t-g)/4+g*((g^2+7*g*t-5*t^2)/24-t)/2 ≤ (t-4)*t^2/16-t/4 := by
  have e := mul_nonneg (sq_nonneg (t-g)) (show 0 ≤ 3*t-g by linarith)
  have f := mul_nonneg (show 0 ≤ 2*g-t by linarith) (sub_nonneg.mpr higher)
  have j := mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)
  linarith only [e,f,j]

theorem balanced_odd {t P loss : ℝ} (h : 5 ≤ t) (prod : 4*P=t^2-1)
    (bound : loss ≤ (t+1)/2) : (t-4)*t^2/16-t/4 ≤ ((t-4)*P-loss)/4 := by
  linarith only [h,prod,congrArg (fun x : ℝ => t*x) prod,bound]

end Screening.Transition
