import Patterns.ThirdBest

/-!
# Optimal word lengths and all ties in the band ending at score three

The two possible minimum lengths are 10 and 30. Every length from
there on wins alone on a nonempty open interval. At a switch the
two adjacent lengths win, with all allowed splits.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Joint LongPattern

def WinsAt (P K n : ℕ) (z : ℝ) : Prop :=
  ∃ c : Center, c.n = n ∧ Wins P K c z

namespace Track

def minimumLength (d : Track) : ℕ := d.origin + d.offset + d.start

variable {d : Track} {K i n : ℕ} {z : ℝ} {hd : d.base = true} {c : Center}

theorem minimum_length (hd : d.base = true) :
    (d.param = 1 ∧ d.minimumLength = 10) ∨ (d.param = 2 ∧ d.minimumLength = 30) := by
  cases d <;> first | contradiction | decide

theorem FirstSwitch.least (h : FirstSwitch hd z i) (hk : K = 2 ∨ K = 3) :
    IsLeast (scores d.param K 3 z) (d.G z (d.start+i)) ∧
      d.G z (d.start+i) < reference d.param K z :=
  ⟨h.best.least hd h.outside hk,h.best.strict hd h.outside hk⟩

theorem FirstSwitch.winners (h : FirstSwitch hd z i) (hk : K = 2 ∨ K = 3) :
    Wins d.param K c z ↔
      c.k = 3 ∧ c.p = d.param ∧ c.base = true ∧ c.start = true ∧
      (c.n = d.minimumLength+i ∨ c.n = d.minimumLength+i+1 ∧ z = switch hd i) := by
  rw [wins_iff hd h.outside hk]
  constructor
  · rintro ⟨j,hj,hb⟩
    refine ⟨hj.score,hj.actual,hj.base.trans hd,hj.start.trans hd,?_⟩
    rw [hj.length,minimumLength]
    rcases (h.all_best j).mp hb with he|⟨he,ht⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,ht⟩
  rintro ⟨he,hp,hb,hu,hn⟩
  rcases hn with hn|⟨hn,ht⟩
  · refine ⟨d.start+i,⟨rfl,hp,hb.trans hd.symm,hu.trans hd.symm,?_,he⟩,h.best⟩
    simp only [hn,minimumLength,Nat.add_assoc]
  refine ⟨d.start+i+1,⟨rfl,hp,hb.trans hd.symm,hu.trans hd.symm,?_,he⟩,
    (h.all_best _).mpr (Or.inr ⟨rfl,ht⟩)⟩
  simp only [hn,minimumLength,Nat.add_assoc]

theorem FirstSwitch.lengths (h : FirstSwitch hd z i) (hk : K = 2 ∨ K = 3) (n : ℕ) :
    WinsAt d.param K n z ↔ n = d.minimumLength+i ∨
      n = d.minimumLength+i+1 ∧ z = switch hd i := by
  constructor
  · rintro ⟨c,rfl,hc⟩
    exact ((h.winners hk).mp hc).2.2.2.2
  intro hn
  obtain ⟨j,hj⟩ : ∃ j, (d.word j).n = n := by
    rcases hn with h'|⟨h',_⟩
    · exact ⟨d.start+i,by simp only [h',word,center,minimumLength,Nat.add_assoc]⟩
    exact ⟨d.start+i+1,by simp only [h',word,center,minimumLength,Nat.add_assoc]⟩
  refine ⟨d.word j,hj,(h.winners hk).mpr ⟨rfl,(d.word_placed j).actual,hd,hd,?_⟩⟩
  rwa [hj]

theorem all_lengths (hd : d.base = true) (hz : d.Outside z) (hk : K = 2 ∨ K = 3) :
    ∃! i, FirstSwitch hd z i ∧ IsLeast (scores d.param K 3 z) (d.G z (d.start+i)) ∧
      d.G z (d.start+i) < reference d.param K z ∧
      ∀ n, WinsAt d.param K n z ↔ n = d.minimumLength+i ∨
        n = d.minimumLength+i+1 ∧ z = switch hd i := by
  obtain ⟨i,h,hu⟩ := has_switch hd hz
  exact ⟨i,⟨h,(h.least hk).1,(h.least hk).2,h.lengths hk⟩,fun j hj => hu j hj.1⟩

theorem at_switch (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i n : ℕ) :
    WinsAt d.param K n (switch hd i) ↔
      n = d.minimumLength+i ∨ n = d.minimumLength+i+1 := by
  have h : FirstSwitch hd (switch hd i) i :=
    ⟨le_refl _,fun _ hj => switch_decreases hd hj⟩
  simpa only [and_true] using h.lengths hk n

theorem unique_length (hd : d.base = true) (hk : K = 2 ∨ K = 3)
    (hl : switch hd i < z) (hu : i = 0 ∨ z < switch hd (i-1)) (n : ℕ) :
    WinsAt d.param K n z ↔ n = d.minimumLength+i := by
  have h : FirstSwitch hd z i := first_iff.mpr ⟨hl.le,hu⟩
  simpa only [hl.ne',and_false,or_false] using h.lengths hk n

theorem wins_alone (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i : ℕ) :
    ∃ b > switch hd i, ∀ z, switch hd i < z → z < b →
      ∀ n, WinsAt d.param K n z ↔ n = d.minimumLength+i := by
  cases i with
  | zero => exact ⟨_,lt_add_one _,fun _ hl _ => unique_length hd hk hl (Or.inl rfl)⟩
  | succ i => exact ⟨_,switch_decreases hd (Nat.lt_succ_self i),
      fun _ hl hu => unique_length hd hk hl (Or.inr hu)⟩

end Track
end Patterns.Weighted.ScoreThree
