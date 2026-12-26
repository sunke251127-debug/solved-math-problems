import Patterns.ThirdExamples

/-!
The IV optimizer is unique up to splits except for adjacent ties.
The possible offsets involve the first *strict* failure. Equality
at a cut still counts that length as passing.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.LongPattern
open Patterns.Weighted.ScoreThree Patterns.Weighted.ScoreThree.Track
open Filter Topology

variable {K n m : ℕ} {z W : ℝ} {c : Center}

example : ¬Wins 1 1 c 110 := by
  apply no_winner le_rfl le_rfl (by decide)
  rw [cap_unbounded le_rfl le_rfl (by decide)]
  exact (show (0:ℝ) ≤ 110 by norm_num)

example (hz : desc.Outside z) (h : Wins 1 3 c z) :
    c.k = 3 ∧ c.p = 1 ∧ c.base = true ∧ c.start = true := by
  obtain ⟨i,hi,_⟩ := has_switch (d := desc) rfl hz
  obtain ⟨hk,hp,hb,hs,_⟩ := (hi.winners (Or.inr rfl)).mp h
  exact ⟨hk,hp,hb,hs⟩

example : WinsAt 1 2 n (switch (d := desc) rfl 0) ↔ n = 10 ∨ n = 11 :=
  at_switch (d := desc) rfl (Or.inl rfl) 0 n

example : WinsAt 2 3 n (switch (d := longer) rfl 5) ↔ n = 35 ∨ n = 36 :=
  at_switch (d := longer) rfl (Or.inr rfl) 5 n

example (h : 0 < W) (he : firstCoeff 2 3 W = 0) :
    Tendsto (switch (d := longer) rfl) atTop (𝓝 W) := switch_limit _ h he

example (i : ℕ) : switch (d := desc) rfl (2*i+2) < cut (d := desc) rfl i ∧
    cut (d := desc) rfl i < switch (d := desc) rfl (2*i+1) :=
  interlace (d := desc) rfl i

example (hz : longer.Outside z) (hf : ∀ l, failureAt 2 3 l z ↔ n ≤ l)
    (hw : WinsAt 2 3 m z) : 30 ≤ m ∧ m+2+3 ≤ 2*n ∧ 2*n ≤ m+2+5 :=
  twice_first (d := longer) rfl (Or.inr rfl) hz hf hw

example : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ z : ℝ, a < z → z < b →
    Realizes 1 2 27 49 z :=
  (attainable (d := desc) (m := 49) (n := 27) rfl (Or.inl rfl) (by decide)).mpr (by decide)

example : ¬∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ z : ℝ, a < z → z < b →
    Realizes 2 3 18 29 z :=
  (attainable (d := longer) (m := 29) (n := 18) rfl (Or.inr rfl) (by decide)).not.mpr (by decide)

example : Realizes 1 3 27 48 5 := Examples.five (Or.inr rfl)
example : Realizes 1 2 27 50 (637/128) := Examples.last_one (Or.inl rfl)
example : Realizes 2 2 157 307 (3201/64) := Examples.first_two (Or.inl rfl)
example : Realizes 2 3 157 309 (12797/256) := Examples.last_two (Or.inr rfl)
example : IsLeast (scores 2 2 3 50) (-7107005582482470464/841361655041362499) :=
  Examples.low_two (Or.inl rfl)

example (hk : K = 2 ∨ K = 3) :
    WinsAt 1 K m (4413436023838113249/10^18) ↔ m = 39532832775638342371 :=
  (Examples.near_one hk m).2

example (hk : K = 2 ∨ K = 3) :
    WinsAt 2 K m (45695533723655195862/10^18) ↔ m = 19576745593164794802414 :=
  (Examples.near_two hk m).2
