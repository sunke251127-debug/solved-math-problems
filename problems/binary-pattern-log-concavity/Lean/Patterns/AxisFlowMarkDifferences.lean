import Patterns.AxisFlowMarkAdjacent

/-!
# Three estimates for the score differences

The first difference uses the factor Y minus one.
The centered second difference uses its square and
one power of the mark increment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_factors (hy : ‖Y‖ ≤ 1) :
    ‖Y^2-1‖ ≤ 2*‖Y-1‖ ∧ ‖Y^2+1‖ ≤ 2 := by
  have hh := norm_add_le Y 1
  have hw := norm_add_le (Y^2) 1
  rw [norm_one] at hh
  rw [norm_one,norm_pow] at hw
  rw [show Y^2-1=(Y+1)*(Y-1) by ring,norm_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hh,hy]) (norm_nonneg _),
    by linarith only [hw,pow_le_one₀ (norm_nonneg _) hy (n:=2)]⟩

theorem mark_form (w : WavePart) (hl : 0 ≤ l) (hy : ‖Y‖ ≤ 1)
    (hg : l*‖Y-1‖ ≤ g) (hh : ‖H‖ ≤ R) (hj : l*‖J‖ ≤ R) :
    ‖w.form l Y H J‖ ≤ (1+g)^2*R := by
  have hr := (norm_nonneg _).trans hh
  have hn := (mul_nonneg hl (norm_nonneg _)).trans hg
  obtain ⟨ha,hb⟩ := mark_factors hy
  have he := mul_le_mul_of_nonneg_left ha hl
  have hs : l*‖Y^2-1‖ ≤ 2*g := by linarith only [hg,he]
  cases w with
  | mid =>
    rw [WavePart.form,norm_mul]
    apply ((mul_le_of_le_one_left (norm_nonneg _) hy).trans hh).trans
    linarith only [mul_nonneg hn hr,mul_nonneg (sq_nonneg g) hr]
  | curv =>
    rw [WavePart.form,norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_of_nonneg hl,
      Complex.norm_two]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    rw [norm_mul,norm_pow,norm_mul]
    have ht := pow_le_pow_left₀ (mul_nonneg hl (norm_nonneg _)) hg 2
    linarith only [mul_le_mul ht hh (norm_nonneg _) (sq_nonneg _),
      mul_le_mul hs hj (mul_nonneg hl (norm_nonneg _)) (by positivity),
      mul_nonneg hn hr,mul_nonneg (sq_nonneg g) hr,hr]
  | skew =>
    rw [WavePart.form,norm_mul,norm_div,Complex.norm_of_nonneg hl,Complex.norm_two]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul hs hh (norm_nonneg _) (by positivity),
      mul_le_mul hb hj (mul_nonneg hl (norm_nonneg _)) (by norm_num),
      mul_nonneg hn hr,mul_nonneg (sq_nonneg g) hr]

end Patterns.Weighted.AxisFlow
