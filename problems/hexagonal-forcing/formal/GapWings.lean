import MomentGaps
import TwinTypes

/-! In a tied pair of first moments the second difference comes
only from pairs of unequal entries on opposite sides of a swap. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

variable {g h : ℕ → ℤ}

def massAt (n : ℕ) (W : List ℕ) (i : ℕ) := feeAt W i+feeAt W (n-i)

def leftHalf (n : ℕ) := (sites n).filter fun i => 2*i<n

theorem in_left : i ∈ leftHalf n ↔ 2*i<n := by
  rw [leftHalf,mem_filter,in_sites]
  exact ⟨And.right,fun p => ⟨by omega,p⟩⟩

def leftDiff (_n : ℕ) (W L : List ℕ) := code W-code L
def rightDiff (n : ℕ) (W L : List ℕ) := code W-rev n (code L)

def swaps (n : ℕ) (W L : List ℕ) := wing n (leftDiff n W L) ∪ wing n (rightDiff n W L)

theorem half_change (s : skewAt n (g-h)) (t : skewAt n (g-rev n h)) :
    halfScore n g-halfScore n h =
    -∑ i ∈ wing n (g-h), (g-h) i * ∑ j ∈ wing n (g-rev n h),
      (g-rev n h) j*impact n i j := by
  have e := bil_diff s
  rw [twice_half,twice_half] at e
  have q : bil n (g-h) (g-rev n h) =
      2*(-∑ i ∈ wing n (g-h), (g-h) i * ∑ j ∈ wing n (g-rev n h),
      (g-rev n h) j*impact n i j) := by
    change ∑ i ∈ sites n, (g-h) i*row n (g-rev n h) i=_
    rw [skew_sum s (row n (g-rev n h)),← sum_neg_distrib,mul_sum]
    refine sum_congr rfl fun i w => ?_
    have b := (in_wing.mp w).1
    rw [row_skew t _ (by omega),row_wing t b]
    ring
  rw [q] at e
  omega

theorem swap_alt (x : parallel n W L) (u : W.sum≤3) (v : L.sum≤3) :
    i ∈ swaps n W L ↔ 2*i<n ∧ feeAt W i≠feeAt W (n-i) := by
  have t (i j : ℕ) : code W i=code L j ↔ feeAt W i=feeAt L j := by
    refine ⟨fun z => amount_inj ((fee_bound W i).trans u) ((fee_bound L j).trans v) z,?_⟩
    exact congrArg amount
  simp only [swaps,mem_union,in_wing,leftDiff,rightDiff,Pi.sub_apply,rev,Ne,sub_eq_zero,t]
  by_cases b : 2*i<n
  · have := x i (by omega)
    omega
  omega

theorem mass_half (W : List ℕ) (l : W.length=n+1) :
    (∑ i ∈ leftHalf n, massAt n W i)+(if n%2=0 then feeAt W (n/2) else 0)=W.sum := by
  let u (i : ℕ) := if 2*i<n then feeAt W i else 0
  let v (i : ℕ) := if 2*i<n then feeAt W (n-i) else 0
  let c (i : ℕ) := if i=n/2 then (if n%2=0 then feeAt W (n/2) else 0) else 0
  have e (i) (h : i ∈ sites n) : feeAt W i=u i+v (n-i)+c i := by
    have y := in_sites.mp h
    unfold u v c
    rw [Nat.sub_sub_self y]
    split_ifs <;> first | omega | subst i;omega
  have t := fee_total W
  rw [l,← show sites n=range (n+1) from rfl,sum_congr rfl e,sum_add_distrib,sum_add_distrib,reflect_sum n v] at t
  have z : ∑ i ∈ sites n, c i=if n%2=0 then feeAt W (n/2) else 0 := by
    simp [c,in_sites,Nat.div_le_self]
  rw [z,← sum_add_distrib] at t
  rw [← t]
  congr 1
  rw [leftHalf,sum_filter]
  exact sum_congr rfl fun i _ => by unfold u v massAt;split <;> simp

end Hex.Honey.Radial