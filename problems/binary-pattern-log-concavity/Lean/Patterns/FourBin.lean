import Patterns.FourRectangle
import Patterns.FourMass

/-! The right neighbor is present. Its minimum length supplies two spare
positions. Keep the two binary boundary choices separate from the length data. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open EdgePath.Law

theorem test_convex (n s i : ℕ) :
    test n s i-test n s (i+2) ≤ 2*(test n s i-test n s (i+1)) := by
  by_cases h : n ≤ i+1
  · have hh := test_anti n s (by omega : i ≤ i+1)
    rw [show test n s (i+2)=test n s (i+1) by
      simp [test,show n-(i+2)=0 by omega,show n-(i+1)=0 by omega]]
    linarith only [hh]
  cases s with
  | zero => simp [test]
  | succ s =>
    have hv : ((n-(i+2)).choose s:ℝ) ≤ ((n-(i+1)).choose s:ℝ) := by
      exact_mod_cast Nat.choose_le_choose s (show n-(i+2) ≤ n-(i+1) by omega)
    have h1 : test n (s+1) i=((n-(i+1)).choose s:ℝ)+test n (s+1) (i+1) := by
      simp only [test,show n-i=(n-(i+1)).succ by omega,Nat.choose_succ_succ,Nat.cast_add]
    have h2 : test n (s+1) (i+1)=((n-(i+2)).choose s:ℝ)+test n (s+1) (i+2) := by
      simp only [test,show n-(i+1)=(n-(i+2)).succ by omega,Nat.choose_succ_succ,Nat.cast_add]
    linarith only [hv,h1,h2]

theorem test_loss (n s j a : ℕ) :
    test n s j-test n s (j+a) ≤ (a:ℝ)*(test n s j-test n s (j+1)) := by
  have step (b : ℕ) :
      test n s (j+b)-test n s (j+b+1) ≤ test n s j-test n s (j+1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc]
      linarith only [ih,test_convex n s (j+b)]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [step a,ih]

theorem test_ratio (n s i : ℕ) (hi : i+s ≤ n) (hs : 1 ≤ s) :
    test n s (i+1)*((n-i:ℕ):ℝ)=test n s i*((n-i-s:ℕ):ℝ) := by
  unfold test
  have h := Nat.choose_mul_succ_eq (n-(i+1)) s
  rw [show n-(i+1)+1=n-i by omega] at h
  exact_mod_cast h

structure Site where
  n : ℕ
  j : ℕ
  s : ℕ
  hs : 1 ≤ s
  hlo : j ≤ s
  hhi : s ≤ j+1
  hlen : j+s+2 ≤ n

namespace Site
variable (a : Site)

def f := test a.n a.s
def F := a.f a.j
def e := a.n-a.j-a.s
def D : ℝ := (a.n-a.j:ℕ)
def q := a.f (a.j+1)/a.F

def r (w : Law) := a.j+w.e.toNat
def h (w : Law) := a.j/2+w.e.toNat
def t (w : Law) := a.e+a.h w

theorem two : 2 ≤ a.e := by unfold e; have := a.hlen; omega

theorem D_eq : a.D=(a.e:ℝ)+a.s := by
  unfold D e
  exact_mod_cast (Nat.sub_add_cancel (show a.s ≤ a.n-a.j by have := a.hlen; omega)).symm

theorem D_pos : 0 < a.D := by
  have := a.hs
  rw [a.D_eq]
  positivity

theorem F_pos : 0 < a.F := by
  unfold F f test
  exact_mod_cast Nat.choose_pos (by have := a.hlen; omega)

theorem q_nn : 0 ≤ a.q := div_nonneg (test_nn _ _ _) a.F_pos.le

theorem q_one : a.q ≤ 1 := (div_le_one a.F_pos).mpr (test_anti _ _ (by omega))

theorem qF : a.q*a.F=a.f (a.j+1) := div_mul_cancel₀ _ a.F_pos.ne'

theorem qD : a.q*a.D=(a.e:ℝ) := by
  apply mul_right_cancel₀ a.F_pos.ne'
  rw [mul_right_comm,a.qF,mul_comm (a.e:ℝ)]
  exact test_ratio _ _ _ (by have := a.hlen; omega) a.hs

theorem length_bound (w : Law) : 2*a.r w ≤ a.n := by
  have := a.hlen
  have := a.hlo
  unfold r
  cases w.e <;> simp <;> omega

theorem cap (w : Law) :
    a.n-2*a.r w+3*w.depth (a.r w)/2=a.s+a.t w := by
  have := a.length_bound w
  have := a.hlen
  unfold Law.depth t h e
  unfold r at *
  omega

theorem t_pos (w : Law) : 1 ≤ a.t w := by have := a.two; unfold t; omega

theorem t_le (w : Law) : (a.t w:ℝ) ≤ a.D := by
  have := a.hlo
  have := a.hs
  rw [D_eq]
  have ht : a.t w ≤ a.e+a.s := by unfold t h; cases w.e <;> simp <;> omega
  exact_mod_cast ht

end Site

end Patterns.Four
