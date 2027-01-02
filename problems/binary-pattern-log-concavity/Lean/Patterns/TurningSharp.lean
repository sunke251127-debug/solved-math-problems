import Patterns.TurningResidual
import Patterns.TurningMinima

/-!
# Every intermediate rounding error recurs

On (r (n+1), r n), the selected length is n+1, for either convention
at the endpoints. The continuous residual on that interval sweeps
from a value approaching q to a value approaching q+1.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Set Filter Topology

variable {t c q d : ℝ} {N : ℕ} {r : ℕ → ℝ} {f : ℝ → ℕ}

theorem Phase.sharp (h : Phase t c r q) (hr : Cuts t d N r c)
    (hc : 0 < c) (hf : ∀ᶠ z in 𝓝[>] t, Bracket N r z (f z)) : Sharp t c q f := by
  refine ⟨h.strip hr hc hf,?_⟩
  intro x hx hn
  obtain ⟨y,hy,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.and hn)
  have hl := h.inverse.eventually_const_lt (show x-1 < q by linarith only [hx.2])
  have hh := (tendsto_add_atTop_nat 1).eventually (h.inverse.eventually_lt_const hx.1)
  obtain ⟨n,hn',hy',h₁,h₂⟩ := ((eventually_ge_atTop N).and
    ((hr.limit.eventually_lt_const hy).and (hl.and hh))).exists
  have ht := (hr.inside (n+1) (by omega)).1
  have hs : ContinuousOn (offsetAt t c (n+1)) (Icc (r (n+1)) (r n)) := by
    intro z hz
    exact (continuousAt_const.sub (continuousAt_const.div (continuousAt_id.sub
      continuousAt_const) (sub_pos.mpr (ht.trans_le hz.1)).ne')).continuousWithinAt
  have h₃ : x < offsetAt t c (n+1) (r n) := by
    rw [offset_step]
    exact sub_lt_iff_lt_add.mp h₁
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc
    (hr.anti n hn' (n+1) (by omega)).le hs (show x ∈ Icc _ _ from ⟨h₂.le,h₃.le⟩)
  have hb : z ∈ Ioo (r (n+1)) (r n) := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · rintro rfl
      exact h₂.ne hz'
    rintro rfl
    exact h₃.ne' hz'
  obtain ⟨hb',ha⟩ := hu (show z ∈ Ioo t y from ⟨ht.trans hb.1,hb.2.trans hy'⟩)
  apply ha
  rw [hb'.index hr hn' hb]
  exact hz'

variable {P K : ℕ} {a : ℝ} {e : Center} {v w : ℕ → ℝ}

namespace Ladder

variable (h : Ladder P K e t a d N v w)
include h

theorem first_phase :
    ∃ q, Phase t (second (quotient e) t/a) v q ∧
      Sharp t (second (quotient e) t/a) q (firstLength N v) := by
  have he : ∀ᶠ n in atTop, limitTest e (v n,invN n) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz := Ioo_subset_Icc_self (h.firstCuts.inside n hn)
    have he' := (h.identities _ hz n hn).limit
    rw [h.target.right h.root_pos h.root hz.1,(h.first _ hz n hn).eq.mpr rfl,
      sub_self] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left (invN_pos (h.start.trans_le hn)).ne'
  obtain ⟨q,hq⟩ := h.rate.phase h.firstCuts (regular_one _ h.rate.den)
    (one_zero _ _) h.pos he
  exact ⟨q,hq,hq.sharp h.firstCuts (div_pos h.pos h.rate.pos)
    (eventually_of_mem self_mem_nhdsWithin fun _ hz => (h.firstCuts.first hz).toBracket)⟩

theorem next_phase :
    ∃ q, Phase t (2*second (quotient e) t/a) w q ∧
      Sharp t (2*second (quotient e) t/a) q (bestLength N w) := by
  have he : ∀ᶠ n in atTop, adjacentTest e (w n,invN n) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz := Ioo_subset_Icc_self (h.nextCuts.inside n hn)
    have he' := (h.identities _ hz n hn).adjacent
    rw [(h.next _ hz n hn).eq.mpr rfl,sub_self] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left
      (sub_pos.mpr (invN_anti (h.start.trans_le hn) (Nat.lt_succ_self n))).ne'
  have hp := mul_pos (by norm_num : (0:ℝ)<2) h.pos
  obtain ⟨q,hq⟩ := h.rate.phase h.nextCuts (regular_two _ h.rate.den)
    (two_zero _ _) hp he
  exact ⟨q,hq,hq.sharp h.nextCuts (div_pos hp h.rate.pos)
    (eventually_of_mem self_mem_nhdsWithin fun _ hz => (h.nextCuts.best hz).toBracket)⟩

end Ladder
end Patterns.Weighted.Turning
