import PulseForm

/-! The second variation detects reversal of a proper subset of
the asymmetric pairs, provided there are at most three such pairs
and, when there are three, each has the minimum possible weight. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h : ℕ → ℤ}

def row (n : ℕ) (h : ℕ → ℤ) (i : ℕ) := ∑ j ∈ sites n, h j*kern n i j

theorem row_skew (s : skewAt n h) : skewAt n (row n h) := by
  intro i p
  rw [row,← reflect_sum n (fun j => h j * kern n (n-i) j),row,← sum_neg_distrib]
  exact sum_congr rfl fun j e => by
    have t := in_sites.mp e
    rw [s _ t,kern_back p t,neg_mul]

theorem row_wing (s : skewAt n h) (x : 2*i<n) :
    row n h i= -∑ j ∈ wing n h, h j*impact n i j := by
  rw [row,skew_sum s (fun j => kern n i j),← sum_neg_distrib]
  exact sum_congr rfl fun j e => by
    rw [← kern_impact x.le (in_wing.mp e).1.le]
    ring

theorem bil_wing (s : skewAt n g) (t : skewAt n h) (r : wing n g={a}) :
    bil n g h=g a*(2*row n h a) := by
  have e : a ∈ wing n g := by rw [r]; exact mem_singleton_self _
  have p := (in_wing.mp e).1
  change ∑ i ∈ sites n, g i*row n h i=_
  rw [skew_sum s (row n h),r,sum_singleton,row_skew t _ (by omega)]
  ring

theorem row_ne (s : skewAt n h) (p : 2*a<n) (d : a∉wing n h)
    (v : 1≤(wing n h).card) (u : (wing n h).card≤2)
    (t : (wing n h).card=2 → ∀ i ∈ wing n h, h i=4 ∨ h i= -4) :
    row n h a≠0 := by
  rw [row_wing s p,neg_ne_zero]
  rcases show (wing n h).card=1 ∨ (wing n h).card=2 by omega with x|x
  · obtain ⟨b,r⟩ := card_eq_one.mp x
    obtain ⟨i,e⟩ := in_wing.mp (show b ∈ wing n h by simp [r])
    rw [r,sum_singleton]
    exact mul_ne_zero e (impact_pos p i).ne'
  obtain ⟨b,c,j,r⟩ := card_eq_two.mp x
  have y : b ∈ wing n h := by simp [r]
  have z : c ∈ wing n h := by simp [r]
  have m := (in_wing.mp y).1
  have l := (in_wing.mp z).1
  have E := impact_ne (ne_of_mem_of_not_mem y d).symm (ne_of_mem_of_not_mem z d).symm j p m l
  have L := impact_pos p m
  have M := impact_pos p l
  rw [r,sum_insert (by simpa using j),sum_singleton]
  rcases t x b y with e|e <;> rcases t x c z with f|f <;> rw [e,f] <;> omega

theorem wings_detect (s : skewAt n g) (t : skewAt n h)
    (d : Disjoint (wing n g) (wing n h)) (p : (wing n g).card=1)
    (q : 1≤(wing n h).card) (u : (wing n h).card≤2)
    (e : (wing n h).card=2 → ∀ i ∈ wing n h, h i=4 ∨ h i= -4) :
    bil n g h≠0 := by
  obtain ⟨a,r⟩ := card_eq_one.mp p
  have m : a ∈ wing n g := by simp [r]
  obtain ⟨x,y⟩ := in_wing.mp m
  rw [bil_wing s t r]
  exact mul_ne_zero y (mul_ne_zero (by decide)
    (row_ne t x (disjoint_left.mp d m) q u e))

end Hex.Honey.Radial