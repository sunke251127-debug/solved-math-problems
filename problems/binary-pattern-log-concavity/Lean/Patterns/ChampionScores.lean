import Patterns.ChampionLiteral
import Patterns.ChampionActive

/-!
# Which scores can represent a minimum?

A candidate score is realized by every split at the specified
length. Each listed center has a candidate with no greater gap.
The comparison is strict unless it is itself a candidate.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Permanent

variable {P K J k : ℕ} {c : Center} {z : ℝ}

theorem odd (h : Slope.Exceptional P K) :
    5 ≤ firstOddAtLeast K ∧ firstOddAtLeast K ≤ P := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;> decide

theorem admissible (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J)
    (h : Candidate P K J k) : K ≤ k ∧ k ≤ J ∧ Permanent.marked P K k false false = true := by
  have hK := (le_firstOddAtLeast K).trans hj
  by_cases hp : P=5
  · have he : K=4 ∨ K=5 := by unfold Slope.Exceptional at hs; omega
    rw [Candidate,if_pos hp] at h
    subst P
    refine ⟨by omega,h.2.2,?_⟩
    change decide (4 ≤ k ∧ k ≤ 14) = true
    rw [decide_eq_true_eq]
    omega
  rw [Candidate,if_neg hp] at h
  subst k
  refine ⟨le_rfl,hK,?_⟩
  rcases hs with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;> decide

theorem picked (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J)
    (hk : k ≤ J) : Candidate P K J (pick P K k) := by
  have hJ := (odd hs).1.trans hj
  unfold Candidate pick
  split_ifs <;> omega

def Position (P k : ℕ) (c : Center) :=
  c.p=P ∧ c.base=false ∧ c.start=false ∧ c.k=k ∧ c.n=2*k+(P-3)

theorem listed (hs : Slope.Exceptional P K) (hj : firstOddAtLeast K ≤ J)
    (h : Candidate P K J k) (hc : Position P k c) : Listed P K c ∧ c.k ≤ J := by
  obtain ⟨hw,hu,hv,hk,hn⟩ := hc
  obtain ⟨hl,hi,hm⟩ := admissible hs hj h
  refine ⟨⟨hs,hw,hk.symm ▸ hl,?_,?_⟩,hk.symm ▸ hi⟩
  · rw [hk,hu]
    exact hn
  rw [hu,hv,hk]
  exact hm

theorem realize (P k : ℕ) (hp : 5 ≤ P) (hk : 1 ≤ k) :
    ∃ c : Center, Position P k c :=
  ⟨⟨false,false,P,0,2*k+(P-3),k,by omega,by omega,hk⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem at_position (h : Listed P K c) (hc : Position P k c) (hz : 0 ≤ z) :
    c.gap z = row P k z := by
  rw [literal h hz,hc.2.1,hc.2.2.1,hc.2.2.2.1,row]

theorem comparison (h : Listed P K c) (hz : 200 ≤ z) :
    row P (pick P K c.k) z ≤ c.gap z ∧
      (c.gap z ≤ row P (pick P K c.k) z → Position P (pick P K c.k) c) := by
  by_cases he : c.base=false ∧ c.start=false ∧ c.k=pick P K c.k
  · have hc : Position P (pick P K c.k) c :=
      ⟨h.width,he.1,he.2.1,he.2.2,by rw [h.length,he.1,← he.2.2,size,if_neg (by decide)]⟩
    exact ⟨(at_position h hc (by linarith)).ge,fun _ => hc⟩
  have hl := replaced h hz he
  exact ⟨hl.le,fun hi => (hl.not_ge hi).elim⟩

end Patterns.Weighted.Champion
