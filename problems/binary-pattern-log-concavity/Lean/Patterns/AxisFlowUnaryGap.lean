import Patterns.AxisFlowUnaryIndices

/-!
# Near-support comparison at width one

The excess is measured against three times k in
the doubled length. The proof also covers zero
weights and lengths below support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_gap (hp : c.p=1) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : 2*c.n ≤ 3*c.k+6000)
    (hm : 0 < c.row z c.k) (hv : 0 < c.row z (c.k+1)) : 1 < c.gap z := by
  obtain ⟨d,j,he,hw,hj⟩ := unary_indices hp hk hz ht hn hv
  obtain ⟨_,_,ha,hb⟩ := neighbors_degree c
  have hl := Space.boundary_le c
  have hL := (unary_row hp hk hz ht (i:=c.k-1) le_rfl (by omega)
    he (j:=j+6) (by omega) (by omega)).2
  have hM := (unary_row hp hk hz ht (i:=c.k) (by omega) (by omega)
    (d:=d+2) (j:=j+3) (by omega) (by omega) (by omega)).1
  have hR := (unary_row hp hk hz ht (i:=c.k+1) (by omega) le_rfl
    (d:=d+4) (by omega) hw (by omega)).2
  have hB : 0 ≤ unaryTarget z c.k (d+2) (j+3) := by
    unfold unaryTarget poissonTerm unaryRate
    positivity
  apply upgrade_score (by omega : 10000 ≤ c.k)
  exact unary_combine (c.row_nonneg _ hz) hm (c.row_nonneg _ hz) hB
    hL hM hR (unary_minor z c.k d hj)

theorem edge_one (hp : c.p=1) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : 2*c.n ≤ 3*c.k+6000) : 1 < c.gap z := by
  have hh : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  rcases (c.row_nonneg c.k hz).eq_or_lt with hm|hm
  · simp only [Center.gap,← hm,zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero,mul_one]
    linarith only [hh]
  rcases (c.row_nonneg (c.k+1) hz).eq_or_lt with hv|hv
  · simp only [Center.gap,← hv,mul_zero,zero_div,sub_zero,mul_one]
    linarith only [hh]
  exact unary_gap hp hk hz ht hn hm hv

end Patterns.Weighted.AxisFlow
