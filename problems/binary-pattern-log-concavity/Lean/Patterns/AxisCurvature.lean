import Patterns.AxisGrowth

/-!
# A discrete three-point comparison

If R₀ = 0 and every third forward difference is at least c, the
second differences of Rₘ/m are at least c/3 for m ≥ 1. Applying this
to H leaves a strictly positive margin for every 0 < y < 1.
-/

noncomputable section
namespace Patterns.Weighted.Axis.Curve
open Set Filter

private def numerator (R : ℕ → ℝ) (m : ℕ) :=
  (m:ℝ)*(m+1)*dd R m - 2*((m:ℝ)*R (m+1) - (m+1)*R m)

private theorem numerator_bound (R : ℕ → ℝ) (c : ℝ) (h0 : R 0 = 0)
    (h : ∀ m, c ≤ dd R (m+1) - dd R m) (m : ℕ) :
    c/3*m*(m+1)*(m+2) ≤ numerator R m := by
  induction m with
  | zero => simp [numerator,h0]
  | succ m ih =>
    have he : numerator R (m+1) = numerator R m +
        ((m:ℝ)+1)*(m+2)*(dd R (m+1) - dd R m) := by
      unfold numerator dd
      push_cast
      ring
    rw [he]
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left (h m)
      (show 0 ≤ ((m:ℝ)+1)*(m+2) by positivity)]

theorem quotient_dd (R : ℕ → ℝ) (c : ℝ) (h0 : R 0 = 0)
    (h : ∀ m, c ≤ dd R (m+1) - dd R m) (m : ℕ) (hm : 1 ≤ m) :
    c/3 ≤ dd (fun i => R i / i) m := by
  have hn := numerator_bound R c h0 h m
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)*(m+1)*(m+2) by positivity)
  unfold numerator dd at hn
  unfold dd
  dsimp only
  push_cast
  field_simp
  linarith only [hn]

/-- This score test has the sign of the first correction at j = m − 1. -/
def test (P : ℕ) (y : ℝ) (m : ℕ) : ℝ := 2*v y m + H P y m / m - m

variable {P : ℕ} {y : ℝ}

theorem curvature (hp : 1 ≤ P) (hy : y ∈ Ioo (0:ℝ) 1) (m : ℕ) (hm : 1 ≤ m) :
    2*y*(1-y)/3 ≤ dd (test P y) m := by
  have hq := quotient_dd (H P y) _ (H_zero P y) (H_ddd hp hy) m hm
  have hv := v_dd_lower hy m
  unfold dd at hq hv ⊢
  unfold test
  dsimp only at hq
  push_cast at hq ⊢
  linarith only [hq,hv]

private theorem next_up {f : ℕ → ℝ} (h : ∀ n, 1 ≤ n → 0 < dd f n)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (he : f i ≤ f j) : f j < f (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h' := h j (by omega)
    unfold dd at h'
    by_cases hj : f j ≤ f (j+1)
    · linarith only [hj,h']
    have hij' : i < j := by
      rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl|hlt
      · exact (hj he).elim
      · exact hlt
    exact (hj (ih hij' (he.trans (lt_of_not_ge hj).le)).le).elim

theorem between {f : ℕ → ℝ} (h : ∀ n, 1 ≤ n → 0 < dd f n)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (ha : f i ≤ 0) (hb : f k ≤ 0) : f j < 0 := by
  by_contra! hm
  have hj := next_up h hi hij (ha.trans hm)
  have hpos : ∀ n, j+1 ≤ n → 0 < f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hm.trans_lt hj
    | succ n hn ih => exact ih.trans (next_up h hi (by omega : i < n) (ha.trans ih.le))
  exact hb.not_gt (hpos k hjk)

theorem eventually_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, 1 ≤ n → c ≤ dd f n) : ∀ᶠ n in atTop, 0 < f n := by
  have hd (n : ℕ) : f 2 - f 1 + n*c ≤ f (n+2) - f (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := h (n+1) (by omega)
      unfold dd at hs
      push_cast
      linarith only [ih,hs]
  obtain ⟨i,hi⟩ := exists_nat_gt ((1-(f 2 - f 1))/c)
  have step (n : ℕ) (hn : i ≤ n) : f (n+1)+1 ≤ f (n+2) := by
    have hn' : (i:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hd n,(div_lt_iff₀ hc).mp hi,mul_le_mul_of_nonneg_right hn' hc.le]
  have low (n : ℕ) : f (i+1)+(n:ℝ) ≤ f (i+1+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := step (i+n) (by omega)
      rw [show i+n+1=i+1+n by omega, show i+n+2=i+1+(n+1) by omega] at hs
      push_cast
      linarith only [ih,hs]
  obtain ⟨j,hj⟩ := exists_nat_gt (-f (i+1))
  filter_upwards [eventually_ge_atTop (i+1+j)] with n hn
  have hm : (j:ℝ) ≤ ((n-(i+1):ℕ):ℝ) := by exact_mod_cast (show j ≤ n-(i+1) by omega)
  have hl := low (n-(i+1))
  rw [Nat.add_sub_of_le (by omega : i+1 ≤ n)] at hl
  linarith only [hj,hm,hl]

end Patterns.Weighted.Axis.Curve
