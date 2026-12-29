import GapParity
import GapBudget

/-! One nonempty wing has just one index. The other has one or
two. A two-index wing uses two single units. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

variable {p q : ℕ → ℤ}

def contrast (n : ℕ) (p q : ℕ → ℤ) :=
  -∑ i ∈ wing n p, p i * ∑ j ∈ wing n q, q j * impact n i j

theorem contrast_symm (n : ℕ) (p q : ℕ → ℤ) : contrast n p q=contrast n q p := by
  simp only [contrast,mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [impact_symm n j i];ring

namespace Split
variable (s : Split n W p q)
include s

theorem val (x : i ∈ wing n p) (h : massAt n W i≤2) :
    (p i=4 ∨ p i= -4) ∧ massAt n W i=1 ∨ (p i=6 ∨ p i= -6) ∧ massAt n W i=2 := by
  rw [s.one _ x]
  exact diff_amount (((s.whole _).mp (mem_union_left _ x)).2) h

theorem two_sites (x : wing n p={i}) (y : wing n q={j}) :
    leastGap n W.sum ≤ |contrast n p q| := by
  have a : i ∈ wing n p := by simp [x]
  have b : j ∈ wing n q := by simp [y]
  have d := ne_of_mem_of_not_mem a (show j∉wing n p from disjoint_left.mp s.disj.symm b)
  have t := s.content i (mem_union_left _ a)
  have u := s.content j (mem_union_right _ b)
  have g := s.small
  obtain ⟨l,f⟩ := s.budget
  rw [x,y,singleton_union,sum_insert (by simpa using d),sum_singleton] at f
  have w := s.val a (by split at f <;> omega)
  have z := s.other.val b (by split at f <;> omega)
  rw [contrast,x,y,sum_singleton,sum_singleton]
  apply two_lower (in_wing.mp a).1 (in_wing.mp b).1 (by omega) (by omega)
  intro m r h k
  rw [if_neg (by omega)] at f
  omega

theorem singles (y : (wing n p).card+(wing n q).card=3)
    (x : i ∈ wing n p) : p i=4 ∨ p i= -4 := by
  have t := s.size.2 y i (mem_union_left _ x)
  have := s.val x (by omega)
  omega

theorem one_side (a : (wing n p).card=1) (b : 1≤(wing n q).card) :
    leastGap n W.sum ≤ |contrast n p q| := by
  have v := s.size.1
  obtain ⟨i,x⟩ := card_eq_one.mp a
  rcases show (wing n q).card=1 ∨ (wing n q).card=2 by omega with y|y
  · obtain ⟨j,z⟩ := card_eq_one.mp y
    exact s.two_sites x z
  obtain ⟨j,k,t,z⟩ := card_eq_two.mp y
  have u : i ∈ wing n p := by simp [x]
  have m : j ∈ wing n q := by simp [z]
  have l : k ∈ wing n q := by simp [z]
  have d := disjoint_left.mp s.disj u
  rw [contrast,x,z,sum_singleton,sum_insert (by simpa using t),sum_singleton]
  exact three_lower (ne_of_mem_of_not_mem m d).symm (ne_of_mem_of_not_mem l d).symm t
    (in_wing.mp u).1 (in_wing.mp m).1 (in_wing.mp l).1
    (s.singles (by omega) u) (s.other.singles (by omega) m)
    (s.other.singles (by omega) l) W.sum

theorem lower (e : contrast n p q≠0) : leastGap n W.sum ≤ |contrast n p q| := by
  have a : wing n p≠∅ := by intro h;simp [contrast,h] at e
  have b : wing n q≠∅ := by intro h;simp [contrast,h] at e
  have y := card_pos.mpr (nonempty_iff_ne_empty.mpr a)
  have z := card_pos.mpr (nonempty_iff_ne_empty.mpr b)
  have := s.size.1
  by_cases v : (wing n p).card=1
  · exact s.one_side v z
  rw [contrast_symm]
  exact s.other.one_side (by omega) y

end Split

theorem tied_gap (l : W.length=n+1) (l' : L.length=n+1)
    (u : W.sum≤3) (v : L.sum≤3) (e : parallel n W L)
    (x : halfScore n (code W)≠halfScore n (code L)) :
    leastGap n W.sum ≤ |halfScore n (code W)-halfScore n (code L)| := by
  obtain ⟨a,b⟩ := fold_skew ((parallel_fold n u v).mp e)
  have h : halfScore n (code W)-halfScore n (code L)=
      contrast n (leftDiff n W L) (rightDiff n W L) := half_change a b
  rw [h]
  exact (swap_split l l' u v e).lower (by rw [← h];exact sub_ne_zero.mpr x)

end Hex.Honey.Radial