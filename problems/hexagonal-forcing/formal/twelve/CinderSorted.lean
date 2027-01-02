import CinderRank

/-! Sort the three parts. The middle threshold depends on whether the largest part is repeated. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def SortedFit (n x y z : ℕ) := 0<x ∧ x≤y ∧ y≤z ∧ 2*x+2*y+z≤n

def Second (n x y z : ℕ) :=
  (y<z ∧ 2*x+y+2*z≤n) ∨ (x<y ∧ y=z ∧ x+4*y≤n)

def Third (n x y z : ℕ) := x<y ∧ y<z ∧ x+2*y+2*z≤n

theorem SortedFit.real (p : SortedFit n x y z) : Fits n x y z := by
  unfold SortedFit at p
  unfold Fits
  omega

theorem three_picks (p : SortedFit n x y z) (q : Third n x y z) :
    (selectList n x y z).card=3 := by
  unfold SortedFit at p
  unfold Third at q
  have e : selectList n x y z={x,y,z} := by
    ext u
    simp [select_mem,Picks]
    omega
  rw [e,card_insert_of_notMem (show x ∉ ({y,z} : Finset ℕ) by simp;omega),card_insert_of_notMem (show y ∉ ({z} : Finset ℕ) by simp;omega),card_singleton]

theorem two_picks (p : SortedFit n x y z) (q : Second n x y z) (r : ¬Third n x y z) :
    (selectList n x y z).card=2 := by
  unfold SortedFit at p
  unfold Second at q
  unfold Third at r
  by_cases d : y<z
  · have e : selectList n x y z={y,z} := by
      ext u
      simp [select_mem,Picks]
      omega
    rw [e,card_insert_of_notMem (show y ∉ ({z} : Finset ℕ) by simp;omega),card_singleton]
  have e : selectList n x y z={x,z} := by
    ext u
    simp [select_mem,Picks]
    omega
  rw [e,card_insert_of_notMem (show x ∉ ({z} : Finset ℕ) by simp;omega),card_singleton]

theorem one_pick (p : SortedFit n x y z) (q : ¬Second n x y z) :
    (selectList n x y z).card=1 := by
  unfold SortedFit at p
  unfold Second at q
  have e : selectList n x y z={z} := by
    ext u
    simp [select_mem,Picks]
    omega
  rw [e,card_singleton]

theorem sorted_count (p : SortedFit n x y z) :
    (2≤(decoded n x y z).card ↔ Second n x y z) ∧
    (3≤(decoded n x y z).card ↔ Third n x y z) ∧
    1≤(decoded n x y z).card ∧ (decoded n x y z).card≤3 := by
  rw [decoder_size p.real]
  by_cases r : Third n x y z
  · rw [three_picks p r]
    have t : Second n x y z := by unfold Third at r;unfold Second;omega
    simp [r,t]
  by_cases q : Second n x y z
  · rw [two_picks p q r]
    simp [q,r]
  rw [one_pick p q]
  simp [q,r]

theorem sharp_two (u : 7≤n) : (decoded n 1 1 2).card=2 := by
  have p : SortedFit n 1 1 2 := by unfold SortedFit;omega
  rw [decoder_size p.real,two_picks p (by unfold Second;omega) (by unfold Third;omega)]

theorem sharp_three (u : 11≤n) : (decoded n 1 2 3).card=3 := by
  have p : SortedFit n 1 2 3 := by unfold SortedFit;omega
  rw [decoder_size p.real,three_picks p (by unfold Third;omega)]

end Shores.Five
end Hex.Honey
