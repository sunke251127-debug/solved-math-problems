import Pulse26
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The first variation has a unit residue modulo 88 per unit of
weight. Subtracting this common part leaves weights that fall by a
factor of at least 25 for each step towards the centre. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

def sites (n : ℕ) := range (n+1)

theorem in_sites : i ∈ sites n ↔ i≤n := by simp [sites,Nat.lt_succ_iff]

theorem reflect_sum {α : Type} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    ∑ i ∈ sites n, g (n-i)=∑ i ∈ sites n, g i := by
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i)
    (fun i _ => in_sites.mpr (Nat.sub_le n i)) (fun i _ => in_sites.mpr (Nat.sub_le n i)) ?_ ?_ (by simp)
  all_goals intro i e; exact Nat.sub_sub_self (in_sites.mp e)

def depth (n i : ℕ) := min i (n-i)
def loadAt (n i : ℕ) := U i*U (n-i)
def dropAt (n i : ℕ) := 1+loadAt n (n/2)-loadAt n i

theorem depth_le (n i : ℕ) : depth n i≤n/2 := by unfold depth;omega

theorem load_symm (e : i≤n) : loadAt n (n-i)=loadAt n i := by
  rw [loadAt,loadAt,Nat.sub_sub_self e,mul_comm]

theorem load_step (e : i<n/2) :
    loadAt n (i+1)-loadAt n i=88*F (n-2*i-1) := by
  have s := U_contrast i (n-2*i-1)
  rw [show i+(n-2*i-1)+1=n-i by omega,show i+(n-2*i-1)=n-(i+1) by omega] at s
  exact s

theorem drop_depth (e : i≤n) : dropAt n (depth n i)=dropAt n i := by
  unfold depth dropAt
  rcases min_choice i (n-i) with z|z
  · rw [z]
  rw [z,load_symm e]

theorem drop_bounds (e : i≤n/2) :
    0<dropAt n i ∧ dropAt n i≤1+88*F (n-2*i) := by
  induction e using Nat.decreasingInduction with
  | self =>
    have := F_size (n-2*(n/2))
    unfold dropAt
    omega
  | of_succ i h ih =>
    have a := load_step h
    have b := F_size (n-2*i-1)
    have g := F_mono.monotone (show n-2*(i+1)≤n-2*i-1 by omega)
    rw [show n-2*i-1+1=n-2*i by omega] at b
    unfold dropAt at *
    omega

theorem drop_positive (e : i≤n) : 0<dropAt n i :=
  (drop_depth e) ▸ (drop_bounds (depth_le n i)).1

theorem drop_deep (x : i≤n) (y : j≤n) (h : depth n i<depth n j) :
    25*dropAt n j≤dropAt n i := by
  rw [← drop_depth x,← drop_depth y]
  have l := depth_le n j
  have a := drop_bounds l
  have b : ∀ u, 25*F u<F (u+1) := by
    intro u
    cases u with
    | zero => decide
    | succ u =>
      have := F_mono (show u<u+1 by omega)
      rw [F_step u]
      omega
  have b := b (n-2*depth n j)
  have z := F_mono.monotone (show n-2*depth n j+1≤n-2*depth n i-1 by omega)
  have t := load_step (h.trans_le l)
  have g := (drop_bounds (show depth n i+1≤n/2 by omega)).1
  unfold dropAt at *
  omega

theorem U_unit (n : ℕ) : ∃ t z : ℤ, t*U n=1+88*z := by
  induction n with
  | zero => exact ⟨1,0,by decide⟩
  | succ n ih =>
    obtain ⟨t,z,e⟩ := ih
    refine ⟨-3*t,3*t*F n-87*z-1,?_⟩
    rw [U_29]
    linarith only [e]

theorem product_mod (i j : ℕ) : ∃ z : ℤ, U i*U j=U (i+j)+88*z := by
  induction i with
  | zero => exact ⟨0,by simp [U]⟩
  | succ i ih =>
    obtain ⟨z,e⟩ := ih
    refine ⟨29*z+F (i+j)-F i*U j,?_⟩
    rw [show i+1+j=i+j+1 by omega,U_29 i,U_29 (i+j)]
    linarith only [e]

end Hex.Honey.Radial
