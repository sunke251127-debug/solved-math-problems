import Patterns.AxisFlowTailCube
import Patterns.AxisBandGain

/-!
# All starting widths at low cutoffs

Within the first-order cap there is a strict
comparison even at actual width one. There the
only case outside the bounded range has cutoff one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

def initialRange (P K : ℕ) : Prop :=
  (1 ≤ P ∧ P ≤ 54 ∧ K ≤ 123) ∨
  (55 ≤ P ∧ (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))

theorem initialRange.bounds (h : initialRange P K) : 1 ≤ P ∧ K ≤ 11555 := by
  rcases h with ⟨hp,_,hk⟩|h
  · omega
  exact lowRange.bounds (.inr h)

theorem initialRange.low (hp : 1 ≤ P) (hu : K ≤ 89) : initialRange P K := by
  rcases lt_or_ge P 55 with hw|hw
  · exact .inl ⟨hp,by omega,by omega⟩
  exact .inr ⟨hw,tail_low_test P hu⟩

theorem initialRange.strict (h : initialRange P K) (hk : 1 ≤ K) (hc : c.fits P K)
    (hh : 10^160 ≤ c.k) (hz : z ∈ cap P K) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  have hm := le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^160) hh
  rcases h with ⟨hp,hw,hu⟩|h
  · rcases le_or_gt 4 c.p with hl|hl
    · exact four_all hp hw hk hu hc hl hh hz.1 hi
    rcases le_or_gt 2 c.p with he|he
    · exact weak_all hp hk hu hc (by omega) hm hz.1 hi
    have hp' := hc.1
    have ha : P=1 := by omega
    have hb : c.p=1 := by omega
    rcases le_or_gt 2 K with ht|ht
    · have hj := firstOddAtLeast_le_of_odd hu (by decide)
      have hf := le_firstOddAtLeast K
      have hs := smallCap.sixteen (by omega : P ≤ 16) hj (by omega)
      exact tail_universal hp hk (by omega) hc hm hz.1 (hs.bound hp hz.1 hz.2) hi
    rcases le_or_gt z 1 with hx|hx
    · exact unit_strict hp hk ⟨hz.1,hx⟩ c hc hi
    rw [ha,show K=1 by omega]
    exact AxisBand.three_large hb (by omega) hx.le
  exact lowRange.strict (.inr h) hk hc
    (le_trans (by norm_num : 10^40 ≤ (10:ℕ)^160) hh) hz.1 hi

end Patterns.Weighted.AxisFlow
