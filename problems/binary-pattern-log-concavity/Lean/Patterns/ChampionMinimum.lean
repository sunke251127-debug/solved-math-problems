import Patterns.ChampionScores

/-!
# The exact minimum among all permanent failures

This theorem concerns the listed centers, including their values
before they fail. Both endpoints of each active range are included,
so a tie retains both scores and every split.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Permanent

variable {P K J k : ℕ} {z : ℝ} {c : Center}

def Minimum (P K J : ℕ) (z : ℝ) (c : Center) :=
  Listed P K c ∧ c.k ≤ J ∧
  ∀ d : Center, Listed P K d → d.k ≤ J → c.gap z ≤ d.gap z

theorem sample (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J)
    (h : Candidate P K J k) :
    ∃ c : Center, Position P k c ∧ Listed P K c ∧ c.k ≤ J := by
  have hl := (admissible hs hj h).1
  obtain ⟨hp,_,hk,_⟩ := bounds hs
  obtain ⟨c,hc⟩ := realize P k hp (by omega)
  exact ⟨c,hc,listed hs hj h hc⟩

theorem row_le (hj : firstOddAtLeast K ≤ J) (hz : 200 ≤ z)
    (ha : Active P K J z k) (hc : Listed P K c) (hi : c.k ≤ J) :
    row P k z ≤ c.gap z :=
  (ha.le (picked hc.parameters hj hi)).trans (comparison hc hz).1

theorem minimum_iff (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J) (hz : 200 ≤ z) :
    Minimum P K J z c ↔ ∃ k, Active P K J z k ∧ Position P k c := by
  have hz' : 0 ≤ z := by linarith
  constructor
  · rintro ⟨hc,hi,hl⟩
    have h (i : ℕ) (he : Candidate P K J i) : c.gap z ≤ row P i z := by
      obtain ⟨d,hp,hd,hu⟩ := sample hs hj he
      rw [← at_position hd hp hz']
      exact hl d hd hu
    have ht := picked hs hj hi
    obtain ⟨h₁,h₂⟩ := comparison hc hz
    exact ⟨_,active_of_le ht (fun i hh => h₁.trans (h i hh)),h₂ (h _ ht)⟩
  rintro ⟨k,ha,hp⟩
  obtain ⟨hc,hi⟩ := listed hs hj (ha.candidate ((odd hs).1.trans hj)) hp
  refine ⟨hc,hi,?_⟩
  rw [at_position hc hp hz']
  exact fun _ hd hu => row_le hj hz ha hd hu

theorem exists_minimum (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J) (hz : 200 ≤ z) :
    ∃ c : Center, Minimum P K J z c := by
  obtain ⟨k,ha⟩ := active_exists P K J z
  obtain ⟨c,hc,_⟩ := sample hs hj (ha.candidate ((odd hs).1.trans hj))
  exact ⟨c,(minimum_iff hs hj hz).mpr ⟨k,ha,hc⟩⟩

end Patterns.Weighted.Champion
