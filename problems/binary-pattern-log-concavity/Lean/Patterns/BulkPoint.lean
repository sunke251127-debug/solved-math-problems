import Patterns.BulkBracket
import Patterns.BulkTransport

/-! At the test radius a weight of 73 p² already pushes the monomer
fraction below 357/400. A smaller radius has precisely that fraction. -/

noncomputable section
namespace Patterns.Density.Barrier
open Set

variable {p : ℕ} {z x : ℝ}

theorem target (hp : 300000 ≤ p) (hz : 73*(p:ℝ)^2 ≤ z) :
    ∃ x ∈ Ioo 0 (testRadius p), share p x z = 0.8925 := by
  have hp' : 0 < p := by omega
  have hl : 0 < 73*(p:ℝ)^2 := by positivity
  obtain ⟨hx,h⟩ := test_mem hp
  apply transport (by omega) hx h (by norm_num) (by norm_num) (hl.trans_le hz)
  have hu := pow_lt_one₀ hx.le h hp'.ne'
  have hb := mul_le_mul hz ((test_powers hp).1.trans
    (pow_le_pow_of_le_one hx.le h.le (Nat.sub_le p 2))) (by norm_num) (hl.trans_le hz).le
  have hm : (1-testRadius p^p)^2 ≤ 1 := by
    have ht : 0 < testRadius p ^ p := pow_pos hx p
    nlinarith
  have ht : 1-testRadius p = 12.013/p := by unfold testRadius; ring
  have hi : (73*(p:ℝ)^2*(1/164980))*(1-testRadius p)^2 = 73*12.013^2/164980 := by
    rw [ht]
    field_simp
  unfold levelPoly
  linarith only [hi,hm,mul_le_mul_of_nonneg_right hb (sq_nonneg (1-testRadius p))]

theorem estimates (hp : 300000 ≤ p) (hx : 0 < x) (hl : x ≤ testRadius p) :
    1 + mean p x ≤ (p:ℝ)/12.013 ∧ geom (x^p) ≤ 1/150000 := by
  have hp' : 0 < p := by omega
  have h := hl.trans_lt (test_mem hp).2
  have hs := sub_pos.mpr h
  constructor
  · apply le_trans (add_le_add le_rfl (mean_le_geom hp' hx h))
    have he : 12.013 / (p:ℝ) ≤ 1-x := by unfold testRadius at hl; linarith
    rw [div_le_iff₀ (by positivity)] at he
    unfold geom
    field_simp
    linarith only [he]
  · have hh := (pow_le_pow_left₀ hx.le hl p).trans (test_powers hp).2
    have hh' : 0 < 1-x^p := by linarith
    unfold geom
    field_simp
    linarith only [hh]

end Patterns.Density.Barrier
