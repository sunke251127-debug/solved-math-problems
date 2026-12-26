import Patterns.ThirdOffset

/-!
# Every admissible offset is sharp on an open interval

For fixed first failure n and proposed optimizer m, choose the
larger of the two lower thresholds. Interlacing puts it below
both upper thresholds whenever they are present. This realizes
every allowed pair with no tie in the minimizing length.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track

variable {d : Track} {hd : d.base = true} {K i j m n : ℕ} {z : ℝ}

theorem room (hd : d.base = true) (hl : d.position i ≤ j+1) (hu : j ≤ d.position i+1) :
    let a := max (cut hd i) (switch hd j)
    ∃ b > a, (i = 0 ∨ b ≤ cut hd (i-1)) ∧ (j = 0 ∨ b ≤ switch hd (j-1)) := by
  let a := max (cut hd i) (switch hd j)
  have hc : i = 0 ∨ a < cut hd (i-1) := by
    apply or_iff_not_imp_left.mpr
    intro hi
    have hb : d.position (i-1)+1 ≤ j := by simp only [position] at hl ⊢; omega
    exact max_lt ((cut_decreases hd) (by omega))
      (((switch_decreases hd).antitone hb).trans_lt (interlace hd _).1)
  have hs : j = 0 ∨ a < switch hd (j-1) := by
    apply or_iff_not_imp_left.mpr
    intro hj
    have hb : j-1 ≤ d.position i := by omega
    exact max_lt ((interlace hd _).2.trans_le ((switch_decreases hd).antitone hb))
      ((switch_decreases hd) (by omega))
  rcases hc with hc|hc <;> rcases hs with hs|hs
  · exact ⟨a+1,lt_add_one _,Or.inl hc,Or.inl hs⟩
  · exact ⟨_,hs,Or.inl hc,Or.inr le_rfl⟩
  · exact ⟨_,hc,Or.inr le_rfl,Or.inl hs⟩
  exact ⟨_,lt_min hc hs,Or.inr (min_le_left _ _),Or.inr (min_le_right _ _)⟩

def Realizes (P K n m : ℕ) (z' : ℝ) := ∀ l : ℕ,
  (failureAt P K l z' ↔ n ≤ l) ∧ (WinsAt P K l z' ↔ l = m)

theorem realize_indices (hd : d.base = true) (hk : K = 2 ∨ K = 3)
    (hl : d.position i ≤ j+1) (hu : j ≤ d.position i+1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ z : ℝ, a < z → z < b →
      Realizes d.param K (d.word i).n (d.minimumLength+j) z := by
  obtain ⟨b,hb,hc,hs⟩ := room hd hl hu
  have hp := (cut_spec hd hk i).1
  refine ⟨_,b,hp.trans_le (le_max_left _ _),hb,?_⟩
  intro z hz hv l
  have hf : FirstFailure hd z i := first_failure_iff.mpr
    ⟨(le_max_left _ _).trans_lt hz,hc.imp_right fun h => hv.le.trans h⟩
  exact ⟨hf.lengths hk l,unique_length hd hk ((le_max_right _ _).trans_lt hz)
    (hs.imp_right fun h => hv.trans_le h) l⟩

theorem attainable (hd : d.base = true) (hk : K = 2 ∨ K = 3)
    (hn : (d.word 0).n ≤ n) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ z : ℝ, a < z → z < b → Realizes d.param K n m z) ↔
      d.minimumLength ≤ m ∧ m+d.param+3 ≤ 2*n ∧ 2*n ≤ m+d.param+5 := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨z,hz,hu⟩ := exists_between hb
    have hr := h z hz hu
    have hw := (hr m).2.mpr rfl
    obtain ⟨c,_,hc⟩ := hw
    have ho : d.Outside z := by
      have hp := (ha.trans hz).le
      refine ⟨hp,?_⟩
      by_contra! he
      have hj : firstOddAtLeast K = 3 := by rcases hk with rfl|rfl <;> decide
      exact no_winner d.param_pos (by omega) (by omega) ⟨hp,by rwa [hj]⟩ hc
    exact twice_first hd hk ho (fun l => (hr l).1) ((hr m).2.mpr rfl)
  rintro ⟨hm,h⟩
  obtain ⟨i,rfl⟩ : ∃ i, n = (d.word i).n := by
    refine ⟨n-(d.word 0).n,?_⟩
    simp only [word,center] at hn ⊢
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨hl,hu⟩ := (offset_iff hd).mpr h
  exact realize_indices hd hk hl hu

end Patterns.Weighted.ScoreThree.Track
