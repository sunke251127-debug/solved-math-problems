import Patterns.AxisPressureVelocity

/-!
# A rational expression at weights of the form a(a+1)

At these arguments the two characteristic roots are a+1
and −a. The formula uses a real a, so all rational trial
roots are included.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch Density.Barrier

variable {a : ℝ} {j : ℕ}

def ratioRoot (a : ℝ) := a/(a+1)

theorem ratio_range (ha : 0 < a) : 0 < ratioRoot a ∧ ratioRoot a < 1 := by
  unfold ratioRoot
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem trial_disc (ha : 0 < a) : disc (a*(a+1)) = 2*a+1 := by
  unfold disc
  rw [show 1+4*(a*(a+1)) = (2*a+1)^2 by ring,Real.sqrt_sq (by positivity)]

theorem root_pair (ha : 0 < a) (ho : j%2=1) :
    (2*a+1) * pol (a*(a+1)) j = (a+1)^(j+1)*(1-ratioRoot a^(j+1)) ∧
    2*pol (a*(a+1)) (j+1) - pol (a*(a+1)) j =
      (a+1)^(j+1)*(1+ratioRoot a^(j+1)) := by
  have ht : 0 ≤ a*(a+1) := by positivity
  have hl : large (a*(a+1)) = a+1 := by rw [large,trial_disc ha]; ring
  have hs : small (a*(a+1)) = -a := by rw [small,trial_disc ha]; ring
  have hq : (a+1)^(j+1)*ratioRoot a^(j+1) = a^(j+1) := by
    rw [← mul_pow,ratioRoot,mul_div_cancel₀ _ (by positivity)]
  have hn : (-a)^(j+1) = a^(j+1) := by
    rw [show j+1=(j/2+1)*2 by omega,mul_comm (j/2+1),pow_mul,pow_mul,neg_sq]
  have hb := binet ht j
  have hc := binet ht (j+1)
  rw [trial_disc ha,hl,hs,hn] at hb
  rw [trial_disc ha,hl,hs,pow_succ (a+1) (j+1),pow_succ (-a) (j+1),hn] at hc
  constructor
  · linarith only [hb,hq]
  apply mul_left_cancel₀ (by positivity : 2*a+1 ≠ 0)
  linarith only [hb,hc,congrArg (fun u : ℝ => (2*a+1)*u) hq]

end Patterns.Weighted.AxisPressure
