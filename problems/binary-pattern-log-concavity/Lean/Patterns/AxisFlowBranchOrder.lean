import Patterns.AxisFlowBranchSector

/-!
# Real parts of roots ordered by modulus

The product is a negative real number. For the
larger root, the real part grows under the
quadratic transformation. The other root points
into the left half-plane.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

open scoped ComplexConjugate

structure BranchPair (q : ℝ) (Z Y W : ℂ) : Prop where
  pos : 0 < q
  lt : q < 1
  sector : 1/2 ≤ Z.re
  lin : Y+W=↑(1-q)*Z
  prod : Y*W= -(q:ℂ)
  order : ‖W‖ ≤ ‖Y‖
  bound : ‖Y‖ ≤ 1

theorem BranchPair.norms (h : BranchPair q Z Y W) :
    ‖Y‖*‖W‖=q ∧ ‖W‖^2 ≤ q ∧ q ≤ ‖Y‖^2 := by
  have hm : ‖Y‖*‖W‖=q := by
    rw [← norm_mul,h.prod,norm_neg,Complex.norm_of_nonneg h.pos.le]
  rw [sq,sq,← hm]
  exact ⟨rfl,mul_le_mul_of_nonneg_right h.order (norm_nonneg _),
    mul_le_mul_of_nonneg_left h.order (norm_nonneg _)⟩

theorem BranchPair.real_product (h : BranchPair q Z Y W) :
    ‖Y‖^2*W.re = -q*Y.re := by
  have he := congrArg (fun x => conj Y*x) h.prod
  change conj Y*(Y*W)=conj Y* -(q:ℂ) at he
  rw [← mul_assoc,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at he
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re] at hr
  linarith only [hr]

theorem BranchPair.parts (h : BranchPair q Z Y W) :
    Z.re ≤ Y.re ∧ W.re ≤ -q*Y.re := by
  have ha := congrArg Complex.re h.lin
  rw [Complex.add_re,Complex.re_ofReal_mul] at ha
  have hb := h.real_product
  have hc := h.norms.2.2
  have hd := h.pos.trans_le hc
  have he := pow_le_one₀ (norm_nonneg _) h.bound (n:=2)
  have hz : 0 < Z.re := lt_of_lt_of_le (by norm_num) h.sector
  have hy : 0 < Y.re := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hn
    linarith only [hh,hb,congrArg (fun t => ‖Y‖^2*t) ha,
      mul_pos hd (mul_pos (sub_pos.mpr h.lt) hz)]
  have hw : W.re ≤ -q*Y.re := by
    apply le_of_mul_le_mul_left _ hd
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right he (mul_pos h.pos hy).le]
  refine ⟨?_,hw⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.lt)
  linarith only [ha,hw]

end Patterns.Weighted.AxisFlow
