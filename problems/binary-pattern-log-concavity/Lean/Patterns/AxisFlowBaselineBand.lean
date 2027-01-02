import Patterns.AxisFlowBaseline
import Patterns.AxisFlowCorrection

/-!
# A uniform interval for unconditioned consumption

Every consecutive increment stays within half
a unit of p/2, even with a boundary weight in
the whole closed unit interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem baseline_band (m : Model Z) (hb : m.boundary ≤ 1) (i : ℕ) :
    (m.p-1)/2 ≤ baseline m i ∧ baseline m i ≤ (m.p+1)/2 := by
  induction i with
  | zero =>
    have hp := m.hp
    have hm := m.hb
    have hx : 0 < m.p+m.boundary := by linarith
    rw [baseline_start,le_div_iff₀ hx,div_le_iff₀ hx]
    constructor
    · nlinarith only [hp,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp)]
    linarith only [mul_nonneg hm (by linarith : 0 ≤ m.p+1)]
  | succ i ih =>
    have h := sub_nonneg.mpr (lead_le m (i+1))
    have ha := mul_le_mul_of_nonneg_left ih.1 h
    have hu := mul_le_mul_of_nonneg_left ih.2 h
    rw [baseline_step]
    constructor <;> linarith only [ha,hu,lead_pos m (i+1)]

theorem monomer_upper (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    monomers m i ≤ i := by
  induction i with
  | zero => simp [monomers,monoMass_zero]
  | succ i ih =>
    have h := (baseline_band m (by rw [hb]; norm_num) i).2
    rw [Nat.cast_succ]
    linarith only [ih,h,baseline_diff m i]

theorem premium_cap (m : Model Z) (hp : m.p = (p:ℝ))
    (hb : m.boundary = 0) (ho : r%2=1) (hc : 0 ≤ Axis.firstCoeff p r m.z) :
    ((r:ℝ)+1)*premium m r ≤ m.p+2 := by
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  have hb' : m.boundary ≤ 1 := by rw [hb]; norm_num
  rw [Nat.cast_succ]
  linarith only [correction_budget m hp hb ho hc,(baseline_band m hb' i).2,
    (baseline_band m hb' (i+1)).2]

end Patterns.Weighted.AxisFlow
