import Patterns.ScoreThreePrefix
import Patterns.ScoreThreeWindow

/-!
# Exact length test for the first three scores

At a given activity outside the cap the failing lengths form one
tail. A single quintic evaluation in direction IV decides membership
at any specified length. This concerns existence of failure, not
minimization of the gap over lengths.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Joint Track LongPattern

def failureAt (P K n : ℕ) (z : ℝ) : Prop :=
  ∃ c : Center, c.n = n ∧ c.k ≤ 3 ∧ fails P K c z

variable {K i n : ℕ} {z : ℝ} {d e : Track}

theorem same_column (hd : d.base = true) (he : e.base = true)
    (hm : d.param = e.param) : d = e := by
  cases d <;> cases e <;> first | rfl | contradiction

theorem iv_length (hd : d.base = true) (he : e.base = true)
    (hm : d.param = e.param) (hn : e.allowed n) :
    ∃ i, n = (d.word i).n := by
  obtain rfl := same_column hd he hm
  refine ⟨n-(d.origin+d.offset),?_⟩
  cases d <;> simp only [base,allowed,word,center,origin,Track.offset] at hd hn ⊢ <;>
    first | contradiction | omega

theorem length_iff (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) :
    failureAt d.param K n z ↔ ∃ i, n = (d.word i).n ∧ fails d.param K (d.word i) z := by
  constructor
  · rintro ⟨c,rfl,he,h⟩
    obtain ⟨_,e,u,hm,hn⟩ := (possible d.param_pos (show 1 ≤ K by omega) he).mp ⟨z,hz,h⟩
    have hl := (hm.signs hk hz).2.mp h
    by_cases hb : e.base = true
    · obtain ⟨i,hi⟩ := iv_length hd hb hm.cutoff hn
      obtain rfl := same_column hd hb hm.cutoff
      have hu : u = d.offset+i := Nat.add_left_cancel (hm.length.symm.trans hi)
      refine ⟨i,hi,((d.word_placed i).signs hk hz).2.mpr ?_⟩
      rwa [← hu]
    have ha : e = asc := by cases e <;> first | rfl | contradiction
    subst e
    have ha : d = desc := by
      have hh := hm.cutoff
      cases d <;> first | rfl | contradiction
    subst d
    have hv := asc_bound (hm.length ▸ hn) hz hl.le
    have hn' : 10 ≤ c.n := hn.1
    refine ⟨c.n-8,show c.n = 7+(1+(c.n-8)) by omega,?_⟩
    exact failure_tail (d := desc) rfl hk hz (desc_first hk hv) (Nat.zero_le _)
  rintro ⟨i,rfl,h⟩
  exact ⟨_,rfl,le_rfl,h⟩

theorem polynomial_test (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) :
    failureAt d.param K (d.word i).n z ↔ d.poly ↑(d.offset+i) z < 0 := by
  rw [length_iff hd hk hz,← ((d.word_placed i).signs hk hz).2]
  refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
  rintro ⟨j,hj,h⟩
  have he : i = j := Nat.add_left_cancel (Nat.add_left_cancel hj)
  rwa [he]

theorem exists_failure (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z)
    (ho : z ∉ cap d.param K) : ∃ i, fails d.param K (d.word i) z := by
  have h₁ : 1 ≤ K := by omega
  have h₂ : K ≤ 3 := by omega
  rw [← exact_window d.param_pos h₁ h₂, window_iff d.param_pos h₁ (first_le h₁ h₂) hz] at ho
  push Not at ho
  obtain ⟨c,hc,he,hi,hl⟩ := ho
  obtain ⟨i,_,hf⟩ := (length_iff hd hk hz).mp
    (show failureAt d.param K c.n z from ⟨c,rfl,he,hc,hi,hl⟩)
  exact ⟨i,hf⟩

theorem first_length (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z)
    (ho : z ∉ cap d.param K) :
    ∃! m, ∀ n, failureAt d.param K n z ↔ m ≤ n := by
  classical
  have hh := exists_failure hd hk hz ho
  let i := Nat.find hh
  have ht : ∀ n, failureAt d.param K n z ↔ (d.word i).n ≤ n := by
    intro n
    rw [length_iff hd hk hz]
    simp only [word,center]
    constructor
    · rintro ⟨j,rfl,h⟩
      have hu : i ≤ j := Nat.find_min' hh h
      omega
    intro hn
    refine ⟨n-(d.origin+d.offset),by omega,?_⟩
    exact failure_tail hd hk hz (Nat.find_spec hh) (show i ≤ n-(d.origin+d.offset) by omega)
  exact ⟨_,ht,fun m hm => le_antisymm ((hm _).mp ((ht _).mpr le_rfl))
    ((ht _).mp ((hm _).mpr le_rfl))⟩

end Patterns.Weighted.ScoreThree
