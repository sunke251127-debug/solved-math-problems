import Patterns.AxisBandContact
import Patterns.AxisBandUniversal

/-!
# Recovery must precede a larger logarithmic drop

A positive drop at a return forces strict activity of the odd
branch. Hence a later departure must have strictly larger drop.
At coincident edges only weak order is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Low Filter

variable {P K J : ℕ} {u v : ℝ} {i m : Center}

theorem Edge.rising (hi : Edge P K J .left u i) (hm : Edge P K J .right v m)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (huv : u < v) (hi' : 0 < fall i.gap u) :
    fall i.gap u < fall m.gap v := by
  have hu := zero_lt_one.trans (hi.arithmetic hp hk).2
  have he : oddBranch P (firstOddAtLeast K) u < scale 1 K :=
    lt_of_not_ge fun h => hi'.not_ge (hi.left_flat hu h)
  have hv : oddBranch P (firstOddAtLeast K) v < oddBranch P (firstOddAtLeast K) u :=
    oddGap_strict (firstOddAtLeast_pos K hk) (by positivity)
      (div_lt_div_of_pos_right huv (by positivity))
  exact ((hi.left_bound hp hu).trans_lt (drop_strict hp hu huv _)).trans_le
    (hm.right_odd hp (hu.trans huv) (hv.trans he).le)

theorem Edge.ordered (hi : Edge P K J .left u i) (hm : Edge P K J .right v m)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (huv : u ≤ v) : fall i.gap u ≤ fall m.gap v := by
  have hu := zero_lt_one.trans (hi.arithmetic hp hk).2
  rcases le_or_gt (fall i.gap u) 0 with hl|hl
  · exact hl.trans (hm.right_bound hp (hu.trans_le huv))
  rcases huv.eq_or_lt with rfl|h
  · have he : oddBranch P (firstOddAtLeast K) u ≤ scale 1 K :=
      le_of_not_gt fun hx => hl.not_ge (hi.left_flat hu hx.le)
    exact (hi.left_bound hp hu).trans (hm.right_odd hp hu he)
  exact (hi.rising hm hp hk h hl).le

theorem necessary (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ d ∈ valid P K, ∀ᶠ J in atTop,
      ∃ (u v w : ℝ) (i m l : Center),
        u ≤ b ∧ b ≤ v ∧ v < w ∧ w ≤ d ∧
        Edge P K J .left u i ∧ Edge P K J .right v m ∧ Edge P K J .left w l ∧
        fall i.gap u ≤ fall m.gap v ∧
        (u < v → 0 < fall i.gap u → fall i.gap u < fall m.gap v) ∧
        (1/4 ≤ drop P (firstOddAtLeast K) v → 1/4 ≤ fall m.gap v) := by
  obtain ⟨b,hb,d,hd,h⟩ := persist hp hk hn
  refine ⟨b,hb,d,hd,?_⟩
  filter_upwards [h] with J hj
  obtain ⟨u,v,w,i,m,l,hu,hv,hvw,hw,hi,hm,hl⟩ := hj
  exact ⟨u,v,w,i,m,l,hu,hv,hvw,hw,hi,hm,hl,hi.ordered hm hp hk (hu.trans hv),
    hi.rising hm hp hk,hm.right_high hp (zero_lt_one.trans (hm.arithmetic hp hk).2)⟩

end Patterns.Weighted.AxisBand
