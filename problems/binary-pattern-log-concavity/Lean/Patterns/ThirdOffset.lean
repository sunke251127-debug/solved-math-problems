import Patterns.ThirdBracket
import Patterns.ThirdFirstIndex

/-!
# A three-integer interval for the optimizer

If the first failing word in the band has length n, all minimizing
lengths m satisfy P+3 ≤ 2n-m ≤ P+5. Interlacing the two sequences
of activity thresholds proves this without rounding a real minimizer.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis

variable {d : Track} {hd : d.base = true} {K i j m n : ℕ} {z : ℝ}

theorem interlace (hd : d.base = true) (i : ℕ) :
    switch hd (d.position i+1) < cut hd i ∧ cut hd i < switch hd (d.position i) := by
  have ht := (cut_spec hd (Or.inr rfl) i).1
  have he := ((d.word_placed i).signs (Or.inr rfl) ht.le).1.mp (cut_contact hd (Or.inr rfl) i)
  obtain ⟨ha,hb⟩ := Interlace.bracket hd i (cut_gt_four hd i).le he
  exact ⟨(switch_sign hd ht _).2.2.mp hb,(switch_sign hd ht _).1.mp ha⟩

theorem FirstFailure.upper (hf : FirstFailure hd z i) :
    switch hd (d.position i+1) < z := (interlace hd i).1.trans hf.1

theorem FirstFailure.lower (hf : FirstFailure hd z i) (hi : 1 ≤ i) :
    z < switch hd (d.position (i-1)) :=
  (hf.2 (i-1) (by omega)).trans_lt (interlace hd _).2

theorem FirstFailure.indices (hf : FirstFailure hd z i) (hs : FirstSwitch hd z j) :
    d.position i ≤ j+1 ∧ j ≤ d.position i+1 ∧
    (z = switch hd j → j < d.position i+1) := by
  have ht := hf.upper
  refine ⟨?_,le_of_not_gt fun h => ht.asymm (hs.2 _ h),?_⟩
  · by_cases hi : i = 0
    · subst i
      cases d <;> simp only [position,pad] <;> omega
    have hh : d.position (i-1) < j := by
      by_contra! he
      exact (hf.lower (by omega)).not_ge (((switch_decreases hd).antitone he).trans hs.1)
    simp only [position] at hh ⊢
    omega
  intro he
  rw [he] at ht
  exact lt_of_not_ge fun hl => ht.not_ge ((switch_decreases hd).antitone hl)

theorem offset_iff (hd : d.base = true) :
    (d.position i ≤ j+1 ∧ j ≤ d.position i+1) ↔
      d.minimumLength+j+d.param+3 ≤ 2*(d.word i).n ∧
      2*(d.word i).n ≤ d.minimumLength+j+d.param+5 := by
  cases d with
  | asc => contradiction
  | desc | longer =>
    simp only [position,minimumLength,pad,word,center,origin,offset,start,param]
    omega

theorem FirstFailure.bounds (hf : FirstFailure hd z i) (hk : K = 2 ∨ K = 3)
    (hw : WinsAt d.param K m z) :
    d.minimumLength ≤ m ∧ m+d.param+3 ≤ 2*(d.word i).n ∧
      2*(d.word i).n ≤ m+d.param+5 := by
  obtain ⟨j,hj,_⟩ := has_switch hd hf.outside
  obtain ⟨ha,hb,hc⟩ := hf.indices hj
  rcases (hj.lengths hk m).mp hw with rfl|⟨rfl,he⟩
  · exact ⟨Nat.le_add_right _ _,(offset_iff hd).mp ⟨ha,hb⟩⟩
  rw [Nat.add_assoc d.minimumLength j 1]
  exact ⟨Nat.le_add_right _ _,(offset_iff hd).mp ⟨by omega,hc he⟩⟩

theorem twice_first (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : d.Outside z)
    (hf : ∀ l, failureAt d.param K l z ↔ n ≤ l) (hw : WinsAt d.param K m z) :
    d.minimumLength ≤ m ∧ m+d.param+3 ≤ 2*n ∧ 2*n ≤ m+d.param+5 := by
  obtain ⟨i,hi,_⟩ := has_first hd hz
  have hn : n = (d.word i).n := le_antisymm
    ((hf _).mp ((hi.lengths hk _).mpr le_rfl)) ((hi.lengths hk _).mp ((hf _).mpr le_rfl))
  rw [hn]
  exact hi.bounds hk hw

end Patterns.Weighted.ScoreThree.Track
