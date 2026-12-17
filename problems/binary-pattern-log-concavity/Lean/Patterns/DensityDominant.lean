import Patterns.DensitySeries

/-! The second root decays on every positive radius. -/

noncomputable section
namespace Patterns.Density
open Filter Topology

variable {p : ℕ} {x z : ℝ}

def second (p : ℕ) (z x : ℝ) : ℝ := words p x - root p z x

theorem root_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < root p z x :=
  div_pos (add_pos (words_pos hp hx h) (gap_pos hx hz)) (by norm_num)

theorem ratio_lt (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    |second p z x / root p z x| < 1 := by
  rw [abs_div,abs_of_pos (root_pos hp hx h hz),div_lt_one (root_pos hp hx h hz),abs_lt]
  have hu := words_pos hp hx h
  have hg : 0 < gap p z x := gap_pos hx hz
  unfold second root
  constructor <;> linarith

theorem poly_roots (p : ℕ) (b : ℝ) (hx : 0 < x) (hz : 0 < z) (k : ℕ) :
    gap p z x * poly p x z b k =
      (root p z x + b) * root p z x ^ k - (second p z x + b) * second p z x ^ k := by
  have ht := characteristic p hx hz
  have hr : second p z x ^ 2 = words p x * second p z x + z*x^p := by
    unfold second
    linarith
  induction k using Nat.twoStepInduction with
  | zero => unfold second root; rw [poly]; ring
  | one => unfold second root; rw [poly]; ring
  | more k h₀ h₁ =>
    rw [poly,mul_add,← mul_assoc, mul_comm (gap p z x) (words p x),mul_assoc,h₁]
    rw [← mul_assoc (gap p z x),mul_comm (gap p z x) (z*x^p),mul_assoc (z*x^p),h₀]
    rw [pow_add (root p z x) k 2,pow_add (second p z x) k 2,ht,hr]
    simp only [pow_succ _ k]
    ring

theorem poly_limit (b : ℝ) (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    Tendsto (fun k => poly p x z b k / root p z x ^ k) atTop
      (𝓝 ((root p z x + b)/gap p z x)) := by
  have hg : 0 < gap p z x := gap_pos hx hz
  have hl := root_pos hp hx h hz
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (ratio_lt hp hx h hz)
  have hs := ((tendsto_const_nhds (x:=root p z x+b)).sub
    (ht.const_mul (second p z x+b))).div_const (gap p z x)
  simp only [mul_zero,sub_zero] at hs
  apply hs.congr'
  filter_upwards with k
  rw [div_pow]
  field_simp
  linarith [poly_roots p b hx hz k]

theorem poly_ratio (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun k => poly p x z b (k+1) / poly p x z b k) atTop
      (𝓝 (root p z x)) := by
  have hg : 0 < gap p z x := gap_pos hx hz
  have hl := root_pos hp hx h hz
  have ht := poly_limit b hp hx h hz
  have hd : (root p z x+b)/gap p z x ≠ 0 := by positivity
  have hs := ((ht.comp (tendsto_add_atTop_nat 1)).div ht hd).const_mul (root p z x)
  rw [div_self hd,mul_one] at hs
  apply hs.congr'
  filter_upwards with k
  simp only [Pi.div_apply,Function.comp_apply,pow_succ]
  rw [div_div_div_comm]
  field_simp

end Patterns.Density
