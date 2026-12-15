import Patterns.ConvLayer

/-! Hypotheses for arbitrary real nonnegative rows. No assumption on the
position of the interval support or its cardinality. -/

noncomputable section
namespace Patterns.Conv

def IntervalRow (a : ℕ → ℝ) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j

/-- Bound with shift s, allowing equality. -/
structure Bound (s c : ℝ) (a : ℕ → ℝ) : Prop where
  shift : 0 ≤ s
  gap : 0 ≤ c
  one : c ≤ 1
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  step : ∀ i : ℕ, ((i:ℝ)+s+2) * (a i * a (i+2)) ≤ ((i:ℝ)+s+2-c) * a (i+1)^2

def Strict (s c : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 0 < a (i+1) →
    ((i:ℝ)+s+2) * (a i * a (i+2)) < ((i:ℝ)+s+2-c) * a (i+1)^2

/-- The normalized slack, with the left boundary value specified separately. -/
def defect (s c : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0 ^ 2
  | i+1 => a (i+1)^2 - (((i:ℝ)+s+2)/((i:ℝ)+s+2-c)) * (a i * a (i+2))

def ratio (a A : ℕ → ℝ) (i : ℕ) : ℝ := a i / A i

def table (a A : ℕ → ℝ) (i j : ℕ) : ℝ := ratio a A i * ratio a A j

variable {s c : ℝ} {A a : ℕ → ℝ}

theorem defect_pos_iff (hs : 0 ≤ s) (hc : c ≤ 1) (a : ℕ → ℝ) (i : ℕ) :
    0 < defect s c a (i+1) ↔
    ((i:ℝ)+s+2) * (a i * a (i+2)) < ((i:ℝ)+s+2-c) * a (i+1)^2 := by
  have hp : 0 < (i:ℝ)+s+2-c := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [defect, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm (a (i+1)^2)]

theorem defect_nn_iff (hs : 0 ≤ s) (hc : c ≤ 1) (a : ℕ → ℝ) (i : ℕ) :
    0 ≤ defect s c a (i+1) ↔
    ((i:ℝ)+s+2) * (a i * a (i+2)) ≤ ((i:ℝ)+s+2-c) * a (i+1)^2 := by
  have hp : 0 < (i:ℝ)+s+2-c := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [defect, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm (a (i+1)^2)]

theorem Strict.defect_pos (h : Strict s c a) (hs : 0 ≤ s) (hc : c ≤ 1)
    {i : ℕ} (hi : 0 < a i) : 0 < defect s c a i := by
  cases i with
  | zero => exact pow_pos hi _
  | succ i => exact (defect_pos_iff hs hc a i).mpr (h i hi)

theorem Profile.defect_eq (p : Profile s c A) (a : ℕ → ℝ) (i : ℕ) :
    defect s c a i = A i^2 * layer (table a A) i 0 := by
  cases i with
  | zero =>
    have h := p.pos 0
    rw [defect, layer, table, ratio]
    field_simp
  | succ i =>
    have h := p.pos i
    have h' := p.pos (i+1)
    have h'' := p.pos (i+2)
    have hc : 0 < (i:ℝ)+s+2-c := by linarith [p.shift, p.one, Nat.cast_nonneg (α := ℝ) i]
    simp only [defect, layer, table, ratio, Nat.add_zero]
    field_simp
    linarith only [congrArg (fun v => a i*a (i+2)*v) (p.eqn i)]

private theorem lc_step {x : ℕ → ℝ} (h : IntervalRow x) (hx : ∀ i, 0 ≤ x i)
    (ho : ∀ i, x i * x (i+2) ≤ x (i+1) * x (i+1)) {i j : ℕ} (hij : i ≤ j) :
    x i * x (j+1) ≤ x (i+1) * x j := by
  induction j, hij using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ j hij ih =>
    rcases (hx i).eq_or_lt with hi|hi
    · rw [← hi, zero_mul]
      exact mul_nonneg (hx _) (hx _)
    rcases (hx (j+2)).eq_or_lt with hk|hk
    · rw [← hk, mul_zero]
      exact mul_nonneg (hx _) (hx _)
    have hj := h hij (show j ≤ j+2 by omega) hi hk
    apply le_of_mul_le_mul_left _ hj
    linarith only [mul_le_mul_of_nonneg_right ih (hx (j+1)),
      mul_le_mul_of_nonneg_left (ho j) hi.le]

namespace Bound
variable (b : Bound s c a)
include b

theorem defect_nn (i : ℕ) : 0 ≤ defect s c a i := by
  cases i with
  | zero => exact sq_nonneg _
  | succ i => exact (defect_nn_iff b.shift b.one a i).mpr (b.step i)

theorem balanced (p : Profile s c A) : Balanced (table a A) := by
  have hn (i : ℕ) : 0 ≤ ratio a A i := div_nonneg (b.nn i) (p.pos i).le
  have hi : IntervalRow (ratio a A) := by
    intro i j k hij hjk hx hy
    have hx' : 0 < a i := by simpa using (lt_div_iff₀ (p.pos i)).mp hx
    have hy' : 0 < a k := by simpa using (lt_div_iff₀ (p.pos k)).mp hy
    exact div_pos (b.interval hij hjk hx' hy') (p.pos j)
  have hstep (i : ℕ) :
      ratio a A i * ratio a A (i+2) ≤ ratio a A (i+1) * ratio a A (i+1) := by
    have h := b.defect_nn (i+1)
    rw [p.defect_eq] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (pow_pos (p.pos _) _))
  exact ⟨fun i k => mul_nonneg (hn i) (hn k), fun i k => mul_comm _ _,
    fun _ _ hij => lc_step hi hn hstep hij⟩

end Bound
end Patterns.Conv
