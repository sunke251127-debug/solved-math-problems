import Patterns.ScoreThreeClassify
import Patterns.ScoreThreeShift

/-!
# The first failing length through score three

At lengths 10 to 12 a contact in direction III already forces
strict failure in direction IV at length eight. In the two IV
columns a contact at any length forces failure at all longer
lengths. Here the length index starts at the first possible
contact, even if the actual contact occurs much later.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis Joint First ScoreTwo

variable {P K u i j : ℕ} {c : Center} {z : ℝ} {d : Track}

namespace Track

def offset : Track → ℕ
  | asc => 4
  | desc => 1
  | longer => 9

def word (d : Track) (i : ℕ) := d.center (d.offset+i)

theorem word_placed (d : Track) (i : ℕ) :
    Placed d d.param (d.word i) (d.offset+i) := d.placed _

theorem all_allowed (hd : d.base = true) (i : ℕ) :
    d.allowed (d.origin+(d.offset+i)) := by
  cases d <;> simp only [base,allowed,offset,origin] at hd ⊢ <;> first | contradiction | omega

theorem step_failure (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z)
    (h : contact d.param K (d.word i) z ∨ fails d.param K (d.word i) z) :
    fails d.param K (d.word (i+1)) z := by
  obtain ⟨hl,hr⟩ := (d.word_placed i).signs hk hz
  have hw : 1 < z ∧ d.poly ↑(d.offset+i) z ≤ 0 := by
    have ht := forced d.param_pos (show 1 ≤ K by omega) hz
      ((d.word_placed i).fits (show K ≤ 3 by omega))
    rcases h with h|h
    · exact ⟨(ht h.2.1 rfl h.2.2.le).2.1,(hl.mp h).le⟩
    exact ⟨(ht h.2.1 rfl h.2.2.le).2.1,(hr.mp h).le⟩
  apply ((d.word_placed _).signs hk hz).2.mpr
  rw [← Nat.add_assoc]
  exact next_neg hd (all_allowed hd i) hw.1.le hw.2

theorem failure_tail (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z)
    (h : fails d.param K (d.word i) z) (hij : i ≤ j) : fails d.param K (d.word j) z := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact step_failure hd hk hz (Or.inr ih)

theorem asc_bound (hu : asc.allowed (asc.origin+u)) (hz : 0 ≤ z)
    (h : asc.poly u z ≤ 0) : 14 < z := by
  have ht : 0 < asc.poly u 14 := by
    simp only [allowed,origin] at hu
    have h₁ : 4 ≤ u := by omega
    have h₂ : u ≤ 6 := by omega
    interval_cases u <;>
      norm_num [poly,ScoreThree.dirIII,difference,pair,trip,quart,b8,b7,b6,b5,b4,b3,b2]
  rcases lt_trichotomy 14 z with h'|h'|h'
  · exact h'
  · exact (ht.not_ge (h' ▸ h)).elim
  exact (ht.asymm (asc.later (by positivity) hz h h')).elim

theorem desc_first (hk : K = 2 ∨ K = 3) (hz : 14 < z) :
    fails 1 K (desc.word 0) z := by
  apply ((desc.word_placed 0).signs hk (by linarith : 0 ≤ z)).2.mpr
  apply desc.later (by positivity) (by norm_num : (0:ℝ) ≤ 14) _ hz
  norm_num [offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b3]

end Track
end Patterns.Weighted.ScoreThree
