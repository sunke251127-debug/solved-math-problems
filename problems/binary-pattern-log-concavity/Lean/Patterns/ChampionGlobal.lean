import Patterns.ChampionBand
import Patterns.ChampionFirst

/-!
# Transfer of the minimizing score to the unrestricted problem

Only a weak comparison at scores above fourteen is required.
The eventual winning affine value is already strictly below
the reference. The high-score input is stated explicitly.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Joint Filter Permanent

variable {P K : ℕ}

def Safe (P K : ℕ) :=
  ∀ᶠ z : ℝ in atTop, ∀ c : Center, 14 < c.k → ¬fails P K c z

def Winner (P K : ℕ) (c : Center) (z : ℝ) :=
  c.fits P K ∧ 0 < c.row z c.k ∧ IsLeast (values P K z) (c.gap z)

theorem safe_of_high (h : High P K 14) : Safe P K := by
  unfold High at h
  unfold Safe
  filter_upwards [h] with z he c hi hf
  exact hf.2.2.asymm (he c hf.1 hi hf.2.1)

theorem safe_of_estimate (h : Slope.Exceptional P K) (he : Recovery.Estimate P K) :
    Safe P K := by
  obtain ⟨hP,_,hK,_⟩ := bounds h
  have hp : 1 ≤ P := by omega
  have hk : 1 ≤ K := by omega
  exact safe_of_high ((fourteen hp hk (odd h).2).mpr
    (escape_iff.mpr (Recovery.no_escape hp hk (odd h).2 he)))

theorem same (hs : Slope.Exceptional P K) (h : Safe P K) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center,
      Winner P K c z ↔ CriticalOrder.bandBest P K 14 c z := by
  obtain ⟨t,ht⟩ := root hs
  obtain ⟨v,_,hv⟩ := ht.witness
  have hp := (by decide : 1 ≤ 5).trans (bounds hs).1
  have hx := (crossing_iff hp (odd hs).2).mp ⟨t,hv⟩
  have hi : v.k ≤ 14 := Nat.le_of_lt_succ hx.scores.2
  unfold Safe at h
  filter_upwards [h,eventually_gt_atTop t] with z hz he c
  have hw := hv.right z he
  constructor
  · rintro ⟨hc,hb,hl⟩
    have hg : c.gap z ≤ v.gap z := hl.2 ⟨v,hw.1,hw.2.1,rfl⟩
    have hu : c.k ≤ 14 := le_of_not_gt fun h' =>
      hz c h' ⟨hc,hb,hg.trans_lt hw.2.2⟩
    refine ⟨hu,hc,hb,⟨c,hc,hu,hb,rfl⟩,?_⟩
    rintro _ ⟨w,hf,_,ha,rfl⟩
    exact hl.2 ⟨w,hf,ha,rfl⟩
  rintro ⟨hu,hc,hb,hl⟩
  have hg : c.gap z ≤ v.gap z := hl.2 ⟨v,hw.1,hi,hw.2.1,rfl⟩
  refine ⟨hc,hb,⟨c,hc,hb,rfl⟩,?_⟩
  rintro _ ⟨w,hf,ha,rfl⟩
  rcases le_or_gt w.k 14 with hi|hi
  · exact hl.2 ⟨w,hf,hi,ha,rfl⟩
  exact le_of_not_gt fun h' => hz w hi ⟨hf,ha,h'.trans (hg.trans_lt hw.2.2)⟩

def score (P K : ℕ) := if P=5 then 7 else K

theorem all_winners (hs : Slope.Exceptional P K) (h : Safe P K) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, Winner P K c z ↔ Position P (score P K) c := by
  have hj := (bounds hs).2.2.2.2.1.trans (by decide : 7 ≤ 14)
  filter_upwards [same hs h,winners hs hj] with z he hw c
  exact (he c).trans (hw c)

theorem all_formula (hs : Slope.Exceptional P K) (h : Safe P K) :
    ∀ᶠ z : ℝ in atTop, IsLeast (values P K z) (row P (score P K) z) := by
  have hj := (bounds hs).2.2.2.2.1.trans (by decide : 7 ≤ 14)
  filter_upwards [same hs h,eventual_band hs hj,eventually_gt_atTop s] with z he hb hz
  have hu := ordered.1.trans (ordered.2.trans hz)
  obtain ⟨c,hc⟩ := exists_minimum hs hj (show 200 ≤ z by linarith)
  have hp := (last_position hs hj hz).mp hc
  have hv := (he c).mpr ((hb c).mpr hc)
  change IsLeast (values P K z) (row P (finalScore P K 14) z)
  rw [← at_position hc.1 hp (by linarith)]
  exact hv.2.2

end Patterns.Weighted.Champion
