import Patterns.StripFamily
import Patterns.FourClass

/-! Sharp common constants at cutoff one, allowing all orientations. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

def initialConstant : ℝ :=
  let p := (w.a:ℝ)+w.b
  let x := w.z*(p+1-w.z)/(p*(p+1)+w.z)^2
  if w.base then
    if w.start then 2/3*(1-2*w.z/p^2) else 1-x
  else
    if w.start then 1-2*x else 1-w.z/p^2

theorem all_initial : w.best false 1 = w.initialConstant := by
  have hp : (1:ℝ) ≤ (w.a:ℝ)+w.b := by exact_mod_cast w.hp
  generalize ht : (w.a:ℝ)+w.b = p at hp
  have hp' := zero_lt_one.trans_le hp
  have hz := w.hz
  have hz' := w.hz'
  have hy : 0 ≤ p+1-w.z := by linarith
  have h₀ : 0 ≤ w.z/p^2 := by positivity
  have h₁ : 0 ≤ 2*w.z^2/(p^2+w.z)^2 := by positivity
  have h₂ : 0 ≤ w.z*(p+1-w.z)/(p*(p+1)+w.z)^2 := by positivity
  have h₃ : 0 ≤ 2*w.z^2*(p+1-w.z)/(p*(p*(p+1)+w.z)+(p+1)*w.z)^2 := by positivity
  have h₄ : 0 ≤ (p+1-w.z)/(p+1)^2 := by positivity
  cases hb : w.base <;> cases hs : w.start <;>
    norm_num [best,initialConstant,cutoff,column,scale,gamma,mass,det,correction,model,ht,hb,hs]
  all_goals
    first | (rw [min_eq_left]; · ring1) | (rw [min_eq_right]; · ring1)
    ring_nf at h₀ h₁ h₂ h₃ h₄ ⊢
    linarith only [h₀,h₁,h₂,h₃,h₄,hz,hy]

/-- Only the descending extra paired with 10 is extremal at fixed p and z. -/
theorem all_orientation_floor :
    2/3*(1-2*w.z/((w.a:ℝ)+w.b)^2) ≤ w.best false 1 ∧
      (w.best false 1 = 2/3*(1-2*w.z/((w.a:ℝ)+w.b)^2) ↔
        w.base=true ∧ w.start=true) := by
  have hp : (1:ℝ) ≤ (w.a:ℝ)+w.b := by exact_mod_cast w.hp
  rw [w.all_initial]
  unfold initialConstant
  generalize (w.a:ℝ)+w.b = p at hp ⊢
  have hp' := zero_lt_one.trans_le hp
  have hz := w.hz
  have hy : 0 ≤ w.z/p^2 := by positivity
  have ht : w.z*(p+1-w.z)/(p*(p+1)+w.z)^2 ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hb : p+1+w.z ≤ p*(p+1)+w.z := by nlinarith
    nlinarith only [sq_nonneg (p+1-3*w.z),pow_le_pow_left₀ (by positivity) hb 2]
  simp only [mul_div_assoc (2:ℝ) w.z (p^2)]
  cases w.base <;> cases w.start <;> simp
  all_goals constructor <;> linarith only [hy,ht]

end Patterns.Weighted.Family
