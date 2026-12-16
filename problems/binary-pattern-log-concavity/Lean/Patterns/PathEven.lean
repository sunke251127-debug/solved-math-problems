import Patterns.PathTotal
import Patterns.PathBin

/-! A positive Cassini determinant on even rows is already strong enough
at the horizontal pair. Newton supplies strictness on the diagonal. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable (w : Law)

theorem tail_upper (r m : ℕ) (hm : m ≤ r) (hmin : r ≤ 2*m ∧ 2*m ≤ r+1)
    (f : ℕ → ℝ) (t : ℝ) (ht : ∀ i, m < i → i ≤ r → f i ≤ t) :
    w.value r f ≤ w.total r*t + w.tile r m*(f m-t) := by
  have h : ∀ i ∈ range (r+1), w.tile r i*f i ≤
      w.tile r i*1*t + (if i=m then w.tile r m*(f m-t) else 0) := by
    intro i hi
    simp only [mem_range] at hi
    by_cases he : i=m
    · subst i
      simp only [if_true]
      exact le_of_eq (by ring)
    rw [if_neg he, add_zero, mul_one]
    by_cases hlo : i<m
    · rw [w.tile_zero _ _ (by omega)]
      simp
    exact mul_le_mul_of_nonneg_left (ht i (by omega) (by omega)) (w.tile_nn _ _)
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul, sum_ite_eq' _ m,
    if_pos (mem_range.mpr (show m < r+1 by omega))] at hs
  exact hs

theorem upper (r m : ℕ) (hm : m ≤ r) (hmin : r ≤ 2*m ∧ 2*m ≤ r+1)
    (f : ℕ → ℝ) (hd : Antitone f) :
    w.value r f ≤ w.total r*f m := by
  simpa using w.tail_upper r m hm hmin f (f m) (fun i hi _ => hd hi.le)

private theorem even_first (h : ℕ) :
    w.seed*w.tile (2*h+2) (h+1) ≤ w.c^2*w.total (2*h+2) := by
  have hu := w.total_mono (show 2 ≤ 2*h+2 by omega)
  rw [total_two] at hu
  have hv := mul_le_of_le_one_right w.c_nn (pow_le_one₀ w.hz w.z_le (n:=h))
  rw [tile_min_even]
  apply le_trans (mul_le_mul_of_nonneg_left hv w.seed_nn)
  unfold seed
  nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg w.c),mul_nonneg w.c_nn w.hz]

private theorem balance {a b C W X : ℝ} (hna : 0 ≤ a) (hab : b ≤ a) (hc : 0 ≤ C)
    (hx : 0 ≤ X) (hu : X ≤ C*a) (hav : X ≤ C*b + W*(a-b))
    (he : w.seed*W ≤ w.c^2*C) :
    w.seed*X^2 ≤ C^2*(w.c^2*a^2 + (w.c-w.z)*a*b) := by
  have h₁ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left hav w.seed_nn
  have h₃ : w.seed*X ≤ C*(w.c^2*a + (w.c-w.z)*b) := by
    unfold seed at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  nlinarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg w.seed_nn hx),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc hna)]

theorem even_horizontal (h : ℕ) (f : ℕ → ℝ) (hd : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (ho : Ordered f) :
    w.total (2*h+2)^2 * (w.value (2*h+1) f * w.value (2*h+3) f) ≤
       (w.total (2*h+1)*w.total (2*h+3)) * w.value (2*h+2) f^2 := by
  have hb := w.balance (hn (h+1)) (hd (show h+1 ≤ h+2 by omega))
    (w.total_pos (2*h+2)).le (w.value_nn (2*h+2) hn)
    (w.upper _ _ (by omega) (by omega) f hd) (w.tail_upper _ _ (by omega) (by omega) f
      (f (h+2)) (fun i hi _ => hd (by omega))) (w.even_first h)
  have hf := mul_le_mul_of_nonneg_left hb (pow_nonneg w.hz (2*h))
  have hg := mul_le_mul_of_nonneg_left (w.even_defect h f ho) (sq_nonneg (w.total (2*h+2)))
  have ht := congrArg (fun x => x*w.value (2*h+2) f^2) (w.total_even h)
  unfold defect at hg
  nlinarith only [hf, hg, ht]

end Law
end Patterns.EdgePath
