import Patterns.AxisBracket
import Patterns.FifthEndpoint

/-!
# The unique minimizing odd score at P = 2

The septic root is the first sign change among all odd scores.
At that root the fifth score still has a strict finite comparison.
The statement for all odd scores quantifies the length cutoff *after*
the score, so it is a columnwise result.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
open Axis Filter Low

variable {t : ℝ} {Z : ℝ}

theorem sole (ht : 0 < t) (he : septic t = 0) : SoleRoot 2 5 t := by
  have h : IntegerTest.Check 2 5 3440365248857920037 3440365248857920038 (10^17) :=
    by decide +kernel
  obtain ⟨v,_,hv⟩ := IntegerTest.certify h
  have eq : v = t := (coeff_strict (by decide : 1 ≤ 2) (by decide : 1 ≤ 5)).injOn
    hv.1.2.1.le ht.le (hv.1.2.2.1.trans ((zero_iff ht.le).mp he).symm)
  exact eq ▸ hv

theorem odd_range (ht : 0 < t) (he : septic t = 0) : oddSafe 2 = Set.Icc 0 t :=
  (sole ht he).1.range (by decide)

/-- At any weight up to and including the root, each fixed odd score
eventually beats its own limit. Above it score five fails. -/
theorem columns_iff (ht : 0 < t) (he : septic t = 0) (w : Family Z)
    (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) :
    (∀ j : ℕ, j%2 = 1 → ∀ᶠ n in atTop,
      0 < w.words n j ∧ oddGap j (w.z/2^2) < w.gap false n j) ↔ w.z ≤ t := by
  constructor
  · intro h
    by_contra! hl
    have hh : 0 < septic w.z := lt_of_not_ge fun hn => hl.not_ge ((range_iff ht he w.hz).mp hn)
    obtain ⟨n,⟨_,h₁⟩,_,h₂⟩ := ((h 5 (by decide)).and (above w hb hs hp hh)).exists
    exact h₁.asymm h₂
  intro hl j ho
  by_cases hj : j = 5
  · subst j
    exact (w.supported_eventually 5).mono fun n hi =>
      ⟨hi,strict w hb hs hp ((range_iff ht he w.hz).mpr hl) n hi⟩
  have hc := ((sole ht he).2 j ho hj).trans_le
    ((coeff_strict (by decide : 1 ≤ 2) (by omega : 1 ≤ j)).antitoneOn w.hz ht.le hl)
  filter_upwards [word_tail w hb hs hp rfl ho] with n hn
  exact ⟨hn.1,by simpa using hn.2.1 hc⟩

end Patterns.Weighted.Fifth
