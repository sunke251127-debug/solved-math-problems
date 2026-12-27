import Patterns.ThreeBitTail
import Patterns.ThreeBitAll
import Patterns.ExcessUnbounded

/-!
# All eventual winners at exactly length three

Keep the same first retained odd score and both splits as
in the score-band theorem. Restricting the extra pattern to
length three removes every hypothesis on high scores. For
the full family the remaining hypothesis concerns longer
extra patterns only.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Filter

variable {K : ℕ}

def wins (K : ℕ) (c : Center) (z : ℝ) :=
  c.p=1 ∧ K ≤ c.k ∧ 0 < c.row z c.k ∧
    ∀ d : Center, d.p=1 → K ≤ d.k → 0 < d.row z d.k → c.gap z ≤ d.gap z

theorem restricted (hk : 2 ≤ K) :
    ∀ᶠ z : ℝ in atTop, ∀ d : Center, wins K d z ↔ Chosen (firstOddAtLeast K) d := by
  let j := firstOddAtLeast K
  obtain ⟨c,hc⟩ := exists_at (firstOddAtLeast_pos K (by omega)) (best j)
  have ha : Chosen j c := hc
  have hu := (fit ha le_rfl).1
  filter_upwards [selection hk le_rfl ha,beyond hk ha,eventually_gt_atTop (0:ℝ)]
    with z he hl hz d
  obtain ⟨hm,hb⟩ := he
  have hw : wins K c z := by
    refine ⟨hc.1,hu.2,hc.support hz,?_⟩
    intro v hp hi hv
    rcases le_or_gt v.k j with ht|ht
    · exact hm.2 ⟨v,⟨hp.ge,hi⟩,ht,hv,rfl⟩
    exact (hl v hp ht).le
  constructor
  · rintro ⟨hp,hi,hd,ho⟩
    have h₁ := ho c hw.1 hw.2.1 hw.2.2.1
    have h₂ := hw.2.2.2 d hp hi hd
    have ht : d.k ≤ j := le_of_not_gt fun h => (hl d hp h).not_ge h₁
    apply (hb d).mp
    exact ⟨ht,⟨hp.ge,hi⟩,hd,by rw [le_antisymm h₁ h₂]; exact hm⟩
  intro h
  have hh := (fit h le_rfl).1.2
  unfold Chosen at h
  exact ⟨h.1,hh,h.support hz,fun v hp hi hv =>
    (hc.same h hz.le).symm.trans_le (hw.2.2.2 v hp hi hv)⟩

theorem from_longer (hk : 2 ≤ K) (hl : Recovery.Estimate 2 K) :
    AllChosen K :=
  all_of_estimate hk (Excess.transfer hl)

end Patterns.Weighted.ThreeBit
