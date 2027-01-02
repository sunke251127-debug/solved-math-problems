import Patterns.AxisFlowEvenError

/-!
# The elementary factor left by the score normalization

When p is at least 49, the square of the ordinary
contribution dominates 9p per slot. The resulting
geometric factor pays for every even index starting at two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem third_power (hi : 2 ≤ i) : (i:ℝ)*(i+2) ≤ 3^i := by
  induction i,hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have ht : (2:ℝ) ≤ i := by exact_mod_cast hi
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [ih,ht,sq_nonneg ((i:ℝ)-2)]

theorem boundary_factor (hp : 49 ≤ p) (hi : 2 ≤ i) :
    (i:ℝ)*(i+2)*(3*p)^i ≤ ((3*p/7)^i)^2 := by
  have hu : (49:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 3*(3*(p:ℝ)) ≤ (3*p/7)^2 := by
    nlinarith only [hu,sq_nonneg ((p:ℝ)-49)]
  have hh := mul_le_mul_of_nonneg_right (third_power hi)
    (pow_nonneg (by positivity : (0:ℝ) ≤ 3*p) i)
  rw [← mul_pow] at hh
  rw [← pow_mul,Nat.mul_comm i,pow_mul]
  exact hh.trans (pow_le_pow_left₀ (by positivity) ht i)

theorem relative_boundary (m : Model Z) (hp : 49 ≤ p) (hr : 1 ≤ R)
    (hi : 2 ≤ i) (hi' : i ≤ R) (ha : Room p R n i a) (hs : s ≤ R) :
    (3*(p:ℝ))^i * tier m p n 0 a s ^ 2 ≤
      (1 / ((i:ℝ)*(i+2))) * tier m p n i a s ^ 2 := by
  have hp' : 4 ≤ p := by omega
  have ht := tier_pos m (by omega : 1 ≤ p) (ha.fewer (Nat.zero_le _)) (show s ≤ 2*R by omega)
  have hh := pow_le_pow_left₀ (by positivity)
    (ordinary_mass m hp' hr hi' ha hs) 2
  rw [mul_pow] at hh
  have hw := mul_le_mul_of_nonneg_right (boundary_factor hp hi)
    (sq_nonneg (tier m p n 0 a s))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  linarith only [hw,hh]

theorem even_margin (m : Model Z) (hp : 49 ≤ p) (hr : 1 ≤ R)
    (hi : 2*j+2 ≤ R) (ha : Room p R n (2*j+3) a) (hs : s ≤ R)
    (hm : m.boundary ≤ 1) :
    tier m p n (2*j+1) a s * tier m p n (2*j+3) a s ≤
    (1 + 1/(((2*j+2:ℕ):ℝ)*(((2*j+2:ℕ):ℝ)+2)))*tier m p n (2*j+2) a s ^ 2 := by
  have he := even_error m (by omega : 4 ≤ p) hr (by omega : 2*j+1 ≤ R) ha hs hm
  have hu := relative_boundary m hp hr (by omega : 2 ≤ 2*j+2) hi
    (ha.fewer (by omega)) hs
  rw [deltaRow] at he
  linarith only [he,hu]

end Patterns.Weighted.AxisFlow
