import Patterns.RecoveryZero
import Patterns.SpaceStable

/-!
# The last interval in every bounded score band

For j≤P outside six exceptions all comparisons are eventually
strict, simultaneously over every word length and pattern split.
In every other case one fixed center at score at most j suffices.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint Filter

variable {P K J : ℕ} {c : Center}

def Good (P K : ℕ) : Prop := firstOddAtLeast K ≤ P ∧ ¬Slope.Exceptional P K

def returns (P K : ℕ) : Bool :=
  decide (firstOddAtLeast K ≤ P ∧ ¬(P=5 ∧ (K=4 ∨ K=5) ∨
    P=6 ∧ (K=4 ∨ K=5) ∨ P=7 ∧ (K=4 ∨ K=6)))

theorem returns_iff (P K : ℕ) : returns P K = true ↔ Good P K := by
  simp only [returns,decide_eq_true_eq,Good,Slope.Exceptional]

theorem positive_impossible (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P)
    (h : Space.possible P K c) :
    ∃ v, Space.Strip c 0 v ∧ Space.threshold c 0 v ≤ Space.pressure P K c 0 v := by
  obtain ⟨m,v,hs,he⟩ := h
  cases m with
  | zero => exact ⟨v,hs,he⟩
  | succ m => exact (he.not_gt (positive_strip hs (by omega) hc hj)).elim

theorem excluded (h : Good P K) (hc : c.fits P K) : ¬ Space.possible P K c := by
  intro hx
  obtain ⟨v,hs,he⟩ := positive_impossible hc h.1 hx
  exact he.not_gt (zero_strip hs hc h.1 h.2)

theorem strict (hp : 1 ≤ P) (hk : 1 ≤ K) (h : Good P K) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      reference P K z < c.gap z := by
  filter_upwards [Space.strict_outside hp hk h.1 J] with z he c hc hi hb
  exact he c hc hi hb fun hx => excluded h hc hx.1.2

theorem witness (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ¬Good P K) :
    ∃ c : Center, c.k ≤ firstOddAtLeast K ∧ ∀ᶠ z : ℝ in atTop, fails P K c z := by
  apply Slope.fixed_failure hp hk
  by_cases he : Slope.Exceptional P K
  · exact .inr he
  exact .inl (lt_of_not_ge fun hj => h ⟨hj,he⟩)

theorem last (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J ↔ Good P K := by
  by_cases h : Good P K
  · filter_upwards [strict hp hk h J,eventually_ge_atTop (0:ℝ)] with z hs hz
    exact iff_of_true ((LongPattern.window_iff hp hk hj hz).mpr fun c hc hi hb =>
      (hs c hc hi hb).le) h
  obtain ⟨c,hi,hc⟩ := witness hp hk h
  filter_upwards [hc] with z he
  exact iff_of_false (fun hz => he.2.2.not_ge (hz.2.1 ⟨c,he.1,hi.trans hj,he.2.1,rfl⟩)) h

theorem recovery_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J) ↔ Good P K := by
  refine ⟨fun h => ?_,fun h => (last hp hk hj).mono fun _ he => he.mpr h⟩
  obtain ⟨_,hz,he⟩ := (h.and (last hp hk hj)).exists
  exact he.mp hz

theorem fixed_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (∃ c : Center, ∀ᶠ z : ℝ in atTop, fails P K c z) ↔ ¬Good P K := by
  constructor
  · rintro ⟨c,hc⟩ h
    obtain ⟨_,he,hs⟩ := (hc.and (strict hp hk h c.k)).exists
    exact he.2.2.asymm (hs c he.1 le_rfl he.2.1)
  intro h
  obtain ⟨c,_,hc⟩ := witness hp hk h
  exact ⟨c,hc⟩

end Patterns.Weighted.Recovery
