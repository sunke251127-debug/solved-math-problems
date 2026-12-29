import Patterns.AxisFlowTransportFirstLarge

/-!
# Remaining centers at the first cutoff

The score bound remains finite, but for wide patterns only the first
fifteen scores remain. Intermediate widths need a bounded weight interval
for scores above seventy-four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

structure FirstCheck (c : Center) (z : ℝ) : Prop where
  width : 4 ≤ c.p
  past : AxisBand.past c.p z
  score : 4 ≤ c.k
  score_lt : c.k < 10^160
  supported : c.three
  length : 2*c.k+c.p ≤ c.n+4
  long : LongWord c → z < 3*(c.p:ℝ)
  wide : 15 ≤ c.p → c.k ≤ 15
  middle : 7 ≤ c.p → 75 ≤ c.k → z ≤ 30002

theorem first_check_iff (hz : 0 ≤ z) :
    z ∈ valid 1 1 ↔ ∀ c : Center, FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [AxisBand.first_window_iff hz]
  constructor
  · exact fun h c H => h c H.width H.past H.score H.supported H.length
  intro h c hp he hk hc hn
  have hi := ((c.three_iff hz (by omega)).mp hc).2.1
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  by_contra! hg
  apply hg.not_ge
  apply h c
  refine ⟨hp,he,hk,?_,hc,hn,?_,?_,?_⟩
  · by_contra! hs
    exact hg.not_ge ((initialRange.low (P:=1) (K:=1) le_rfl (by decide)).strict le_rfl hf hs
      (AxisBand.first_cap hz) hi).le
  · intro hl
    by_contra! hw
    have hy := (loaded_contact le_rfl le_rfl hf hp hl hz hw hg.le).1
    omega
  · intro hw
    by_contra! hs
    exact hg.not_ge (first_large_strict hw (by omega) hz hi).le
  intro hw hs
  by_contra! hu
  exact hg.not_ge (first_middle_strict hw hs hu hi).le

end Patterns.Weighted.AxisFlow
