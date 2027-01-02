import Patterns.AxisFlowDoubleRow
import Patterns.AxisFlowEdgeTotal

/-!
# The width-two comparison near the support

Up to 100000 units above twice the central index,
all three counts can be compared to the same
factorial profile. Zero neighboring counts are
handled directly from the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.gap (h : DoubleRoot z t e) (hp : c.p=2)
    (hk : 1000000000000000000 ≤ c.k) (hn : c.n ≤ 2*c.k+100000)
    (hv : c.three) : 1 < c.gap z := by
  have hm := ((c.three_iff h.nonneg (by omega)).mp hv).2.1
  obtain ⟨hl,_,ha,hb⟩ := neighbors_degree c
  have hd : degreeAt c (c.k+1) ≤ c.n := by
    cases h₁ : c.base <;> cases h₂ : c.start <;>
      simp [Center.three,degreeAt,degreeShift,rowShift,h₁,h₂] at hv ⊢ <;> omega
  let j := c.n-degreeAt c (c.k+1)
  let r := c.k-1+rowShift c-boundary c
  have hj : j ≤ 100000 := by omega
  have hL := (h.row hp hk (i:=c.k-1) le_rfl (by omega)
    (j:=j+4) (by omega) (by omega)).2
  have hM := (h.row hp hk (i:=c.k) (by omega) (by omega)
    (j:=j+2) (by omega) (by omega)).1
  have hR := (h.row hp hk (i:=c.k+1) (by omega) le_rfl
    (j:=j) (by omega) (by omega)).2
  have hw := Space.boundary_le c
  rw [show c.k+rowShift c-boundary c=r+1 by unfold r; omega] at hM
  rw [show c.k+1+rowShift c-boundary c=r+2 by unfold r; omega] at hR
  apply upgrade_score (by omega : 100000 ≤ c.k)
  exact short_combine (E:=1/4000000) (by norm_num) (by norm_num) (by norm_num)
    (c.row_nonneg _ h.nonneg) hm (c.row_nonneg _ h.nonneg)
    (h.target _ _ _) hL hM hR (h.minor c.k r (by decide : 3 ≤ 100000) hj)

theorem edge_two (hp : c.p=2) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+100000) : 1 < c.gap z := by
  obtain ⟨t,e,h⟩ := double_root hz ht
  by_cases hv : c.three
  · exact h.gap hp hk hn hv
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun hh => hv ((c.support_fixed hz (by omega) _).mp hh)) (c.row_nonneg _ hz)
  simp only [Center.gap,hr,mul_zero,zero_div,sub_zero,mul_one]
  have hh : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  linarith only [hh]

theorem SaddleAt.two (h : SaddleAt c z x) (hp : c.p=2)
    (hk : 1000000000000000000 ≤ c.k) (hz : 0 < z) (ht : z ≤ 1187800)
    (hg : c.gap z ≤ 1) :
    2*c.k+100000 < c.n ∧ 49000 < waveSD c z x^2 := by
  have hn : 2*c.k+100000 < c.n :=
    lt_of_not_ge fun hh => hg.not_gt (edge_two hp hk hz.le ht hh)
  have hh := h.total_lower (n:=100000) (by omega) hk hz ht (by decide) hn
  norm_num at hh
  exact ⟨hn,by linarith only [hh]⟩

end Patterns.Weighted.AxisFlow
