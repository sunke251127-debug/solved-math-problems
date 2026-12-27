import Patterns.UniformBounds

/-!
# Two ways of expanding the change in the product

Write X = A − A₀ and Y = C − C₀. When there is room, use
X C₀ + A Y. Otherwise use X C + A₀ Y. This choice is what keeps
the final coefficient linear in z over the entire half-line.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {p n M z A B C X Y : ℝ}

theorem times_right (hp : 0 ≤ p) (hm : 0 ≤ M) (hz : 0 ≤ z)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : n*p*A ≤ 512*M^3*B)
    (hy : p*Y ≤ M*z*n*B) : p^2*A*Y ≤ 512*M^4*z*B^2 := by
  calc
    _ = p*A*(p*Y) := by ring
    _ ≤ p*A*(M*z*n*B) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = M*z*B*(n*p*A) := by ring
    _ ≤ M*z*B*(512*M^3*B) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem times_idle (hp : 0 ≤ p) (hn : 0 ≤ n) (hm : 0 ≤ M) (hz : 0 ≤ z)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hs : n*p*A ≤ 512*M^3*B)
    (hd : p^2*X ≤ 16*M*z*A) (hc : C ≤ n*p*B) :
    p^2*X*C ≤ 8192*M^4*z*B^2 := by
  calc
    _ ≤ p^2*X*(n*p*B) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 16*M*z*A*(n*p*B) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = 16*M*z*B*(n*p*A) := by ring
    _ ≤ 16*M*z*B*(512*M^3*B) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem times_short (hp : 0 < p) (hm : 1 ≤ M) (hz : 0 ≤ z)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hn : n ≤ M*p)
    (hd : p^4*X ≤ 4096*M*z*B) (hc : C ≤ M*n*p*B) :
    p^2*X*C ≤ 8192*M^4*z*B^2 := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have h₁ : C ≤ M^2*p^2*B := by
    linarith only [hc,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ M*p*B)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ ≤ p^2*(p^2*X*(M^2*p^2*B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
    _ = M^2*p^2*B*(p^4*X) := by ring
    _ ≤ M^2*p^2*B*(4096*M*z*B) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 2*M by linarith)
        (by positivity : 0 ≤ M^3*z*B^2*p^2)]

end Patterns.Weighted.Uniform
