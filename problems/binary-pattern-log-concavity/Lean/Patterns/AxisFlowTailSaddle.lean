import Patterns.AxisFlowTailCompact

/-!
# The saddle from a pointwise comparison

When the actual width and score are large, a
short word at or below the target supplies all
the hypotheses of the saddle estimates. There is
no need to assume a contact or a local minimum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem below_saddle (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 55 ≤ c.p) (hs : 278 ≤ c.k) (hz : 0 < z)
    (hl : Below c) (hi : 0 < c.row z c.k) (hg : c.gap z ≤ reference P K z) :
    ∃ x, ∃ h : SaddlePoint c z x, h.range := by
  have hu := (AxisFlow.length hp hk hz.le hc (by omega : 8 ≤ c.p) hg).2
  unfold Recovery.total at hu
  have hr := supported hz.le hi hg
  obtain ⟨x,hx,_⟩ := saddle_word (by omega : 3 ≤ c.p) hz hr
  let H : SaddlePoint c z x := ⟨hz,hx,hx.loss hl hz hw (by omega)⟩
  refine ⟨x,H,hw,hs,by omega,hl,above_floor hp hc hw hs hl.short hz.le hg,
    scale_activity hp hc hz.le (short_contact hp hc hw hs hl.short hz.le hg),?_⟩
  rw [H.score_eq hi]
  exact hg.trans (FiniteAxis.monotone hp hk hz.le hc.1 hc.2)

theorem wide_saddle (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 55 ≤ c.p) (hs : 278 ≤ c.k) (hz : 0 < z)
    (ht : z/(c.p:ℝ)^2 ≤ 506) (hi : 0 < c.row z c.k) (hg : c.gap z ≤ reference P K z) :
    ∃ x, ∃ h : SaddlePoint c z x, h.range := by
  apply below_saddle hp hk hc hw hs hz _ hi hg
  unfold Below
  by_contra! hl
  rcases le_total (usable c) ((3*slotsAt c+4)*c.p) with hu|hu
  · exact hg.not_gt (central_strict hp hk hc hw hs hl hu hz.le)
  exact hg.not_gt (long_strict hp hk hc hw hs hu hz.le ht)

end Patterns.Weighted.AxisFlow
