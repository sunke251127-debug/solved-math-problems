import Patterns.EventualColumns

/-! An algebraic parameter for the positive root of the first odd gap.
The two fractions are tanh(s) and tanh((j+1)s) in the analytic proof. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Switch Low

structure Critical (j : ℕ) (t : ℝ) : Prop where
  odd : j%2 = 1
  pos : 0 < t
  eq : oddGap j t = 0

def theta (t : ℝ) := Real.sqrt (1/(1+4*t))
def frac (x : ℝ) := (1-x)/(1+x)
def multi (m : ℕ) (x : ℝ) := frac ((frac x)^m)

private theorem pol_min {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    t^i ≤ pol t (2*i) ∧ ((i:ℝ)+1)*t^i ≤ pol t (2*i+1) := by
  induction i with
  | zero => simp [pol]
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+1+2 by omega,
      pol.eq_3 t (2*i+1),pol.eq_3 t (2*i),Nat.cast_succ,pow_succ]
    have hi := pol_pos ht (2*i+1)
    constructor
    · nlinarith only [hi,mul_le_mul_of_nonneg_left ih.1 ht]
    · nlinarith only [hi,mul_le_mul_of_nonneg_left ih.1 ht,mul_le_mul_of_nonneg_left ih.2 ht]

private theorem pol_closed {r t : ℝ} (he : t*(1-r)^2 = r) (k : ℕ) :
    pol t k * ((1+r)*(1-r)^k) = 1-(-r)^(k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [pol]
    | 1 => simp [pol]; ring
    | i+2 =>
      have a := ih i (by omega)
      have b := ih (i+1) (by omega)
      rw [pol.eq_3,pow_succ (-r) (i+2),pow_succ (-r) (i+1),pow_add (1-r) i 2]
      rw [pow_succ (-r) (i+1),pow_succ (1-r) i] at b
      linear_combination (1-r)*b + r*a + (1+r)*(1-r)^i*pol t i * he

theorem frac_mem {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < frac x ∧ frac x < 1 := by
  unfold frac
  exact ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem theta_mem {t : ℝ} (ht : 0 < t) : 0 < theta t ∧ theta t < 1 := by
  unfold theta
  have h : 0 < (1:ℝ)/(1+4*t) := by positivity
  refine ⟨Real.sqrt_pos_of_pos h,?_⟩
  nlinarith [Real.sq_sqrt h.le,(div_lt_one (by linarith : 0 < 1+4*t)).mpr
    (show 1 < 1+4*t by linarith)]

theorem multi_mem {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    0 < multi m x ∧ multi m x < 1 := by
  obtain ⟨h,h'⟩ := frac_mem hx hu
  exact frac_mem (pow_pos h m) (pow_lt_one₀ h.le h' hm.ne')

namespace Critical
variable {t : ℝ} {j : ℕ} (h : Critical j t)
include h

theorem mass_eq : pol t j ^ 2 = ((j:ℝ)+1)*t^j := by
  have hs : 0 < scale 1 j := by unfold scale; positivity
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h.eq).resolve_left hs.ne')
  have hp := pol_pos h.pos.le j
  rw [loss] at he
  field_simp at he
  exact he

theorem weight_lower : (j:ℝ)+1 ≤ 4*t := by
  have ho := h.odd
  obtain ⟨i,rfl⟩ : ∃ i, j=2*i+1 := ⟨j/2,by omega⟩
  have he := h.mass_eq
  rw [pow_succ t, show t^(2*i)=(t^i)^2 by rw [← pow_mul,mul_comm]] at he
  push_cast at he ⊢
  have ht := h.pos
  have h₁ := (pol_min ht.le i).2
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((i:ℝ)+1)*(t^i)^2)
  linarith only [he,h₂]

theorem bound_theta : ((j:ℝ)+2)*(theta t)^2 ≤ 1 := by
  have ht := h.pos
  rw [theta,Real.sq_sqrt (by positivity),← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  linarith [h.weight_lower]

theorem fraction_eq :
    let x := theta t
    let v := multi (j+1) x
    ((j:ℝ)+1)*(1-v^2) = v^2*(1-x^2) := by
  let x := theta t
  let r := frac x
  have ht := h.pos
  obtain ⟨hx,hx'⟩ := theta_mem ht
  obtain ⟨hr,hr'⟩ := frac_mem hx hx'
  have hx0 : 0 < x := hx
  have hr0 : 0 < r := hr
  have hx2 : x^2 = 1/(1+4*t) := Real.sq_sqrt (by positivity)
  have he : t*(1-r)^2 = r := by
    unfold r frac
    field_simp at hx2 ⊢
    linear_combination hx2
  have he' : (1+r)^2*(1-x^2) = 4*r := by
    unfold r frac
    field_simp
    ring
  have ev : Even (j+1) := Nat.even_iff.mpr (by have := h.odd; omega)
  have hs := congrArg (fun a : ℝ => a^2) (pol_closed he j)
  dsimp only at hs
  rw [ev.neg_pow,mul_pow,h.mass_eq,mul_pow,← pow_mul (1-r),mul_comm j 2,
    pow_mul, mul_assoc, mul_left_comm (t^j),← mul_pow, he] at hs
  change ((j:ℝ)+1)*(1-((1-r^(j+1))/(1+r^(j+1)))^2) =
    ((1-r^(j+1))/(1+r^(j+1)))^2*(1-x^2)
  field_simp
  linear_combination (1-x^2)*hs - ((j:ℝ)+1)*r^j * he'

end Critical
end Patterns.Weighted.Eventual
