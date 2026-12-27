import Patterns.ThreeBitCompare
import Patterns.ThreeBitTies
import Patterns.RecoveryClassification

/-!
# Pointwise exclusion at every other position

All patterns of length at least four can be compared with the
single reference for (P,K)=(2,1). Its limiting rate 1/3 is smaller
than the rate attained in the selected length-three column.
At length three even rows have zero slope.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Joint Filter Topology

variable {P K j : ℕ} {c e : Center} {v : ℝ}

theorem beats_reference (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 v))
    (hv : Ray.rate P (firstOddAtLeast K) < v) :
    ∀ᶠ z : ℝ in atTop, c.gap z < reference P K z := by
  filter_upwards [hs.eventually_const_lt hv,eventually_gt_atTop (0:ℝ)] with z he hz
  have ht : 0 < scale 1 K := by unfold scale; positivity
  linarith only [ht,(lt_div_iff₀ hz).mp he,Slope.lower hp hk hz.le]

theorem odd_min (hk : 2 ≤ K) : 3 ≤ firstOddAtLeast K := by
  have := firstOddAtLeast_odd K
  have := le_firstOddAtLeast K
  omega

theorem fails_late (hk : 2 ≤ K) (hc : Chosen (firstOddAtLeast K) c) :
    ∀ᶠ z : ℝ in atTop, fails 1 K c z := by
  have ho := firstOddAtLeast_odd K
  have hi : Ray.rate 1 (firstOddAtLeast K) < top (firstOddAtLeast K) := by
    simpa [Ray.rate] using (margin (odd_min hk) ho).2
  unfold Chosen at hc
  have hl := beats_reference (by decide : 1 ≤ 1) (by omega : 1 ≤ K) (hc.limit ho) hi
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with z h hz
  exact ⟨⟨hc.1.ge,(le_firstOddAtLeast K).trans_eq hc.2.2.2.1.symm⟩,hc.support hz,h⟩

theorem wider (hj : 3 ≤ j) (ho : j%2=1) (hc : Chosen j c) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ e : Center, 2 ≤ e.p → e.k ≤ J → 0 < e.row z e.k →
      c.gap z < e.gap z := by
  have h : Recovery.Good 2 1 := by rw [← Recovery.returns_iff]; decide
  have hr := Recovery.strict (by decide) le_rfl h J
  have hi : Ray.rate 2 (firstOddAtLeast 1) < top j :=
    lt_trans (by norm_num [Ray.rate,firstOddAtLeast]) (margin hj ho).1
  unfold Chosen at hc
  have hl := beats_reference (by decide : 1 ≤ 2) (le_refl 1) (hc.limit ho) hi
  filter_upwards [hr,hl] with z he hh e hp hu hb
  exact hh.trans (he e ⟨hp,e.hk⟩ hu hb)

theorem other (hk : 2 ≤ K) (hc : Chosen (firstOddAtLeast K) c)
    (he : e.fits 1 K) (hn : ¬Chosen (firstOddAtLeast K) e) :
    ∀ᶠ z : ℝ in atTop, 0 < e.row z e.k → c.gap z < e.gap z := by
  have hj := odd_min hk
  have ho := firstOddAtLeast_odd K
  rcases lt_or_ge e.p 2 with hp|hp
  · have hp' : e.p=1 := le_antisymm (Nat.le_of_lt_succ hp) he.1
    by_cases h : Ratio.needed e ≤ e.n
    · rcases few hj ho hp' (firstOddAtLeast_le_of_odd
        (show K ≤ e.k+rowShift e from he.2.trans (Nat.le_add_right _ _))) with hl|hl|⟨d,hd,hh⟩
      · unfold Chosen at hc
        have hi := (scaled ((Ratio.needed_iff e).mp h)).eventually_lt (hc.limit ho) hl
        filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with z hz hu _
        exact neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right hu).mp hz)
      · exact (hn hl).elim
      exact (eventually_gt_atTop (0:ℝ)).mono fun _ hz _ => resolve hd hc hh hz
    filter_upwards [fails_late hk hc,eventually_ge_atTop (0:ℝ)] with z hf hz _
    exact hf.2.2.trans (lt_of_not_ge fun hh => h (Ratio.small hp.le hz hh))
  exact (wider hj ho hc e.k).mono fun _ hz => hz e hp le_rfl

end Patterns.Weighted.ThreeBit
