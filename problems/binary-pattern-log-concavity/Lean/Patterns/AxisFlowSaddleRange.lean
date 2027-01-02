import Patterns.AxisFlowSaddleAdjust
import Patterns.AxisFlowArcWitness
import Patterns.FiniteAxisOrder

/-!
# An intrinsic test for the large actual parameters

The comparisons now use only the parameters of
a single observed word family. The original cutoffs
enter when the witness is selected.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand AxisPressure LocalAxis

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

def SaddlePoint.score (h : SaddlePoint c z x) :=
  arcScore c.k (saddleScale c) ((h.panel .before).basic c z (saddleScale c))

def SaddlePoint.signedBound (h : SaddlePoint c z x) (d : ArcSide) :=
  (h.panel d).bound c z (saddleScale c)

theorem SaddlePoint.score_eq (h : SaddlePoint c z x) (hi : 0 < c.row z c.k) :
    h.score = c.gap z :=
  (h.panel .before).gap h.weight.le hi (saddle_scale_pos c)

def SaddlePoint.range (h : SaddlePoint c z x) : Prop :=
  55 ≤ c.p ∧ 278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧ Below c ∧ AboveFloor c ∧
    z/(c.p:ℝ)^2 ≤ 85*((c.k:ℝ)+2)^2 ∧ h.score ≤ reference c.p c.k z

def SaddlePoint.exception (h : SaddlePoint c z x) : Prop :=
  (z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < h.score ∧ h.signedBound .before < 3/100) ∨
  (h.score < 944/1000 ∧ (h.score < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧
    1/4 < h.signedBound .after)

theorem saddle_range {d : Side} (hp : 1 ≤ P) (hk : 278 ≤ K) (h : Point P K d z c)
    (hb : Bounds P K z c) (hl : Below c) :
    ∃ x, ∃ H : SaddlePoint c z x, H.range := by
  have hw := hb.1
  have hs := hb.2.1
  have hc := h.2.2.1.1
  have hz := zero_lt_one.trans (h.arithmetic hp (by omega)).2
  obtain ⟨x,hx,_⟩ := saddle_word (by omega : 3 ≤ c.p) hz h.rows
  let H : SaddlePoint c z x := ⟨hz,hx,hx.loss hl hz hw (by omega)⟩
  have hg := h.2.2.1.2.2.le
  refine ⟨x,H,hw,hs,hb.2.2.1,hl,above_floor hp hc hw hs hl.short hz.le hg,
    scale_activity hp hc hz.le (hb.2.2.2.2.1 hl.short),?_⟩
  rw [H.score_eq h.rows.2.1]
  exact hg.trans (FiniteAxis.monotone hp (by omega : 1 ≤ K) hz.le hc.1 hc.2)

end Patterns.Weighted.AxisFlow
