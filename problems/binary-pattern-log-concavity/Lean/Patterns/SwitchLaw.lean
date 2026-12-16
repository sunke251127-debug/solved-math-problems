import Patterns.WeightedFamily
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! A comparison function for 10 with a descending extra factor. The
only variable in the column choice is the rescaled hit weight z/p². -/

noncomputable section
namespace Patterns.Weighted.Switch

def pol (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => pol x (k+1) + x*pol x k

def loss (k : ℕ) (x : ℝ) : ℝ := x^k / (pol x k)^2

/-- The sign of the difference at consecutive columns, after multiplication
by (k+2)(k+3), is the sign of compareAt k x - 1 for positive even k. -/
def compareAt (k : ℕ) (x : ℝ) : ℝ :=
  ((k:ℝ)+3)*(k+1)^2*loss k x + ((k:ℝ)+2)^3*loss (k+1) x

theorem pol_pos {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 < pol x k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [pol]
    | j+2 =>
      rw [pol]
      exact add_pos_of_pos_of_nonneg (ih _ (by omega))
        (mul_nonneg hx (ih _ (by omega)).le)

private theorem pol_cont (k : ℕ) : Continuous (fun x => pol x k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [pol, continuous_const]
    | j+2 =>
      simp only [pol]
      exact (ih (j+1) (by omega)).add (continuous_id.mul (ih j (by omega)))

theorem compare_continuous (k : ℕ) : ContinuousOn (compareAt k) (Set.Icc (0:ℝ) 1) := by
  have hl (j : ℕ) : ContinuousOn (loss j) (Set.Icc (0:ℝ) 1) := by
    unfold loss
    exact (continuousOn_id.pow _).div ((pol_cont j).continuousOn.pow _)
      (fun x hx => (sq_pos_of_pos (pol_pos hx.1 j)).ne')
  exact (continuousOn_const.mul (hl k)).add (continuousOn_const.mul (hl (k+1)))

private theorem cross {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
    a^(k+1)*pol (b^2) (k+1) < b^(k+1)*pol (a^2) (k+1) := by
  have hb : 0 < b := ha.trans_lt hab
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa [pol] using hab
    | j+1 =>
      have h₁ := ih j (by omega)
      have h₂ : a^j*pol (b^2) j ≤ b^j*pol (a^2) j := by
        cases j with
        | zero => simp [pol]
        | succ i => exact (ih i (by omega)).le
      have hl : 0 ≤ a^(j+1)*pol (b^2) (j+1) :=
        mul_nonneg (pow_nonneg ha _) (pol_pos (sq_nonneg _) _).le
      have ht := (mul_le_mul_of_nonneg_right hab.le hl).trans_lt
        (mul_lt_mul_of_pos_left h₁ hb)
      rw [pol,pol]
      simp only [pow_succ a j,pow_succ b j,pow_succ a (j+1),pow_succ b (j+1)] at ht ⊢
      nlinarith only [ht,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (a*b))]

theorem loss_strict (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    loss k x < loss k y := by
  have hy := hx.trans h.le
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have hc := cross (Real.sqrt_nonneg x) (Real.sqrt_lt_sqrt hx h) j
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at hc
  have hn := mul_nonneg (pow_nonneg (Real.sqrt_nonneg x) (j+1)) (pol_pos hy (j+1)).le
  have hs := pow_lt_pow_left₀ hc hn (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm (j+1) 2,pow_mul,pow_mul,
    Real.sq_sqrt hx,Real.sq_sqrt hy] at hs
  exact (div_lt_div_iff₀ (sq_pos_of_pos (pol_pos hx _))
    (sq_pos_of_pos (pol_pos hy _))).mpr hs

theorem compare_strict (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    compareAt k x < compareAt k y :=
  add_lt_add (mul_lt_mul_of_pos_left (loss_strict k hk hx h) (by positivity))
    (mul_lt_mul_of_pos_left (loss_strict (k+1) (by omega) hx h) (by positivity))

end Patterns.Weighted.Switch
