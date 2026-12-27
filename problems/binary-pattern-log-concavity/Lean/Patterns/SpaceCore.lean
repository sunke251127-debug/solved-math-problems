import Patterns.SpaceWalk

/-!
# Choosing the dimer positions

The term with i dimers and no boundary step is a binomial
multiplicity times the remaining ordinary walk. The recurrence
keeps the index shift explicit, even when every tile is a dimer.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset

variable {p s n r i a : ℕ}

def core (p s n r i a : ℕ) :=
  ((r-i).choose i : ℝ) * walk p s n (r-2*i) (a+i*p)

theorem over (hr : r < 2*i) (p s n a : ℕ) : core p s n r i a = 0 := by
  rw [core,Nat.choose_eq_zero_of_lt (by omega : r-i < i),Nat.cast_zero,zero_mul]

theorem diag (p s n i a : ℕ) : core p s n (2*i) i a = shifted n s (a+i*p) := by
  rw [core,show 2*i-i = i by omega,Nat.sub_self,Nat.choose_self,Nat.cast_one,one_mul,walk]

theorem start (p s n r a : ℕ) : core p s n r 0 a = walk p s n r a := by
  simp [core]

theorem core_zero (p s n r a : ℕ) :
    core p s n (r+1) 0 a = ∑ j ∈ range p, core p s n r 0 (a+j+1) := by
  simp only [start,walk]

theorem core_inside (h : 2*i < r) (p s n a : ℕ) :
    core p s n (r+2) (i+1) a =
      (∑ j ∈ range p, core p s n (r+1) (i+1) (a+j+1)) + core p s n r i (a+p) := by
  let q := r-2*i-1
  have he : r-2*i = q+1 := by unfold q; omega
  have hj : r+1-2*(i+1) = q := by unfold q; omega
  have hw (j : ℕ) : a+j+1+(i+1)*p = a+(i+1)*p+j+1 := by omega
  simp only [core,show r+2-(i+1) = r-i+1 by omega,show r+1-(i+1) = r-i by omega,
    show r+2-2*(i+1) = q+1 by omega,hj,he,hw,show a+p+i*p = a+(i+1)*p by ring,
    Nat.choose_succ_succ,Nat.cast_add]
  rw [← mul_sum,walk]
  ring

theorem core_step (p s n r i a : ℕ) :
    core p s n (r+2) (i+1) a =
      (∑ j ∈ range p, core p s n (r+1) (i+1) (a+j+1)) + core p s n r i (a+p) := by
  rcases lt_trichotomy (2*i) r with hr|hr|hr
  · exact core_inside hr p s n a
  · subst r
    rw [show 2*i+2 = 2*(i+1) by ring,diag,diag]
    simp only [over (by omega : 2*i+1 < 2*(i+1)),sum_const_zero,zero_add]
    rw [show a+p+i*p = a+(i+1)*p by ring]
  simp only [over hr,over (by omega : r+2 < 2*(i+1)),over (by omega : r+1 < 2*(i+1)),
    sum_const_zero,zero_add]

end Patterns.Weighted.Space
