import Patterns.DimerSignTiling

/-!
# A simultaneous shift of length and number of dimers

A reflection of a pair with different lengths requires a diagonal
shift rather than an ordinary adjacent step. Only the difference
of the two lengths occurs in this argument.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a i j : ℤ}

def changeBy (a i : ℤ) := ((a:ℝ)-2*i)/(i+1)

theorem W_move (a : ℤ) (hi : 0 ≤ i) :
    W (a+1) (i+1) = W a i * changeBy a i := by
  have hi' : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  rw [changeBy,← mul_div_assoc,eq_div_iff (by positivity),W_shift]

theorem change_mono (hi : 0 ≤ i) (hj : i ≤ j) (ha : 2*j ≤ a) :
    changeBy a j ≤ changeBy a i := by
  have hx : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hy : (i:ℝ) ≤ j := by exact_mod_cast hj
  have hz := hx.trans hy
  have hp : 0 ≤ (a:ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  rw [changeBy,changeBy,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ (a:ℝ)+2 by positivity) (sub_nonneg.mpr hy)]

theorem translate_nat (a : ℤ) (h : i ≤ j) (d : ℕ) :
    W a i * W (a+d) (j+d) ≤ W (a+d) (i+d) * W a j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a+(d.succ:ℤ)=a+d+1 by omega,show i+(d.succ:ℤ)=i+d+1 by omega,
      show j+(d.succ:ℤ)=j+d+1 by omega]
    rcases (W_nonneg a i).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]
      exact mul_nonneg (W_nonneg _ _) (W_nonneg _ _)
    rcases (W_nonneg (a+d+1) (j+d+1)).eq_or_lt with hy|hy
    · rw [← hy,mul_zero]
      exact mul_nonneg (W_nonneg _ _) (W_nonneg _ _)
    have hi := (W_bounds hx).1
    have hj := (W_bounds hy).2
    have hs : 0 ≤ changeBy (a+d) (j+d) := by
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 2*(j+d) ≤ a+d by omega)))
        (by exact_mod_cast (show 0 ≤ j+d+1 by omega))
    rw [W_move _ (show 0 ≤ j+d by omega),W_move _ (show 0 ≤ i+d by omega),← mul_assoc,
      mul_right_comm _ (changeBy (a+d) (i+d))]
    exact mul_le_mul ih (change_mono (by omega) (by omega) (by omega)) hs
      (mul_nonneg (W_nonneg _ _) (W_nonneg _ _))

theorem translate (a : ℤ) (h : i ≤ j) {d : ℤ} (hd : 0 ≤ d) :
    W a i * W (a+d) (j+d) ≤ W (a+d) (i+d) * W a j := by
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, d=(b:ℤ) := ⟨d.toNat,by omega⟩
  exact translate_nat a h b

end Patterns.Weighted.DimerSign
