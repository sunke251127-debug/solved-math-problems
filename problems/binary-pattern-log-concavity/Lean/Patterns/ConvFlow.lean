import Patterns.ConvCurve

/-! A monotone array giving the identity between two consecutive totals. -/

noncomputable section
namespace Patterns.Conv

/-- The splitting coefficients for adjacent diagonals. Only the first
coordinate has an extra boundary row. -/
structure Flow (n : ℕ) (r t : ℕ → ℝ) (h : ℕ → ℕ → ℝ) : Prop where
  low : ∀ k ≤ n, h 0 k = 0
  high : ∀ k ≤ n, h (n+1) k = 1
  first : ∀ i ≤ n, h i 0 = 0
  last : ∀ i ≤ n, h (i+1) n = 1
  step : ∀ i ≤ n, ∀ k ≤ n, h i k ≤ h (i+1) k
  balance : ∀ i ≤ n, ∀ k < n,
    r (k+1) * t k = r i * t k * h i (k+1) + r (k+1) * t i * (1-h (i+1) k)

def square (r t : ℕ → ℝ) (i k : ℕ) : ℝ :=
  curve r t (min i k - 1) (max i k)

def splitAt (n : ℕ) (r t : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if i = 0 then 0 else if i = n+1 then 1 else r k * square r t i k

namespace Geometry

variable {n i k : ℕ} {r t : ℕ → ℝ} (g : Geometry n r t)

private theorem symm (r t : ℕ → ℝ) (i k : ℕ) : square r t i k = square r t k i := by
  rw [square, square, min_comm i, max_comm i]

include g

theorem square_pos (hi : 0 < i) (hin : i ≤ n) (hk : 0 < k) (hkn : k ≤ n) :
    0 < square r t i k := g.curve_pos (by omega) (by omega)

theorem square_right (hi : 0 < i) (hin : i ≤ n) : square r t i n = 1 / r n := by
  simp only [square, min_eq_left hin, max_eq_right hin]
  exact g.curve_right (by omega)

theorem square_mono (hi : 0 < i) (hin : i < n) (hk : 0 < k) (hkn : k ≤ n) :
    square r t i k ≤ square r t (i+1) k := by
  by_cases h : i < k
  · simp only [square, min_eq_left h.le, min_eq_left (show i+1 ≤ k by omega), max_eq_right h.le, max_eq_right (show i+1 ≤ k by omega),
      Nat.add_sub_cancel]
    conv_rhs => rw [show i = i-1+1 by omega]
    exact g.curve_fst (by omega) hkn
  · have hki : k ≤ i := by omega
    have hki' : k ≤ i+1 := by omega
    simp only [square, min_eq_right hki, min_eq_right hki', max_eq_left hki, max_eq_left hki']
    exact g.curve_snd (by omega) hin

private theorem balance_lt (hik : i < k) (hk : k ≤ n) :
    r k * t i * square r t (i+1) k - r i * t k * square r t i (k+1) = t i - t k := by
  have hik' : i ≤ k+1 := by omega
  simp only [square, min_eq_left (show i+1 ≤ k by omega), max_eq_right (show i+1 ≤ k by omega), min_eq_left hik', max_eq_right hik',
    Nat.add_sub_cancel]
  exact g.curve_eq hik hk

theorem square_balance (hi : i ≤ n) (hk : k ≤ n) :
    r k * t i * square r t (i+1) k - r i * t k * square r t i (k+1) = t i - t k := by
  rcases lt_trichotomy i k with h|h|h
  · exact g.balance_lt h hk
  · subst k
    rw [symm r t i (i+1)]
    ring
  · rw [symm r t (i+1) k, symm r t i (k+1)]
    linarith only [g.balance_lt h hi]

omit g in
private theorem mid (hi : 0 < i) (hin : i ≤ n) (k : ℕ) :
    splitAt n r t i k = r k * square r t i k := by
  simp only [splitAt, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ n+1)]

theorem right_col (hi : i ≤ n) : splitAt n r t (i+1) n = 1 := by
  rcases hi.eq_or_lt with h|h
  · subst i
    simp [splitAt]
  rw [mid (by omega) h, g.square_right (by omega) h]
  have hp := g.rpos (show 0 < n by omega) le_rfl
  field_simp

theorem split_first (hk : 0 < k) (hkn : k ≤ n) : 0 < splitAt n r t 1 k := by
  rw [mid (by omega) (by omega)]
  exact mul_pos (g.rpos hk hkn) (g.square_pos (by omega) (by omega) hk hkn)

theorem split_last (hk : k < n) : splitAt n r t n k < 1 := by
  have hn : 0 < n := by omega
  have hp := g.rpos hn le_rfl
  rw [mid hn le_rfl, symm r t n k]
  rcases (Nat.zero_le k).eq_or_lt with h|h
  · rw [← h, g.left, zero_mul]
    exact zero_lt_one
  rw [g.square_right h hk.le, ← div_eq_mul_one_div]
  exact (div_lt_one hp).mpr (g.up hk le_rfl)

private theorem split_step (hi : i ≤ n) (hk : k ≤ n) :
    splitAt n r t i k ≤ splitAt n r t (i+1) k := by
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [show splitAt n r t (n+1) k = 1 by simp [splitAt]]
    rcases hk.eq_or_lt with h|h
    · subst k
      cases n with
      | zero => simp [splitAt]
      | succ n => exact (g.right_col (Nat.le_succ n)).le
    · exact (g.split_last h).le
  rcases (Nat.zero_le k).eq_or_lt with h|h
  · subst k
    simp [splitAt, g.left, show i ≠ n+1 by omega, show i ≠ n by omega]
  rcases (Nat.zero_le i).eq_or_lt with h'|h'
  · subst i
    simpa only [splitAt, if_true] using (g.split_first h hk).le
  rw [mid h' hi, mid (by omega) e]
  exact mul_le_mul_of_nonneg_left (g.square_mono h' e h hk) (g.rnn hk)

theorem flow : Flow n r t (splitAt n r t) := by
  refine ⟨fun k _ => by simp [splitAt], fun k _ => by simp [splitAt], ?_,
    fun _ hi => g.right_col hi, fun _ hi _ hk => g.split_step hi hk, ?_⟩
  · intro i hi
    simp [splitAt, g.left, show i ≠ n+1 by omega]
  intro i hi k hk
  have hs := g.square_balance hi hk.le
  have hs1 : r i * t k * splitAt n r t i (k+1) =
      r i * t k * (r (k+1) * square r t i (k+1)) := by
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [← h, g.left, zero_mul, zero_mul, zero_mul]
    · rw [mid h hi]
  have hs2 : r (k+1) * t i * (1-splitAt n r t (i+1) k) =
      r (k+1) * t i * (1-r k * square r t (i+1) k) := by
    rcases hi.eq_or_lt with h|h
    · rw [h, g.right, mul_zero, zero_mul, zero_mul]
    · rw [mid (by omega) h]
  rw [hs1, hs2]
  linarith only [congrArg (fun v => r (k+1)*v) hs]

end Geometry

/-- When the rates are flat away from the two endpoints, all mass splits
at the anti-diagonal. This handles ordinary log-concavity directly. -/
theorem flat_flow {n : ℕ} {r t : ℕ → ℝ}
    (hr' : ∀ i, 0 < i → i ≤ n → r i = r 1)
    (ht' : ∀ i < n, t i = t 0) :
    Flow n r t (fun i k => if n < i+k then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp [hk.not_gt]
  · intro k hk; exact if_pos (by omega)
  · intro i hi; simp [hi.not_gt]
  · intro i hi; exact if_pos (by omega)
  · intro i hi k hk; split_ifs <;> first | omega | exact zero_le_one | exact le_rfl
  intro i hi k hk
  by_cases h : n < i+(k+1)
  · rw [if_pos h, if_pos (by omega : n < i+1+k), hr' i (by omega) hi,
      hr' (k+1) (by omega) hk]
    ring
  · rw [if_neg h, if_neg (by omega : ¬ n < i+1+k), ht' i (by omega), ht' k hk]
    ring

end Patterns.Conv
