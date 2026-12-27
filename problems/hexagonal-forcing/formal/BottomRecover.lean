import MixSolve
import SpreadSolve
import SupportOrder
import TwoVariations

/-! The bottom coefficient determines a light word up to reversal for every length. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L P : List ℕ} {k : ℕ}

theorem solo_equal (hd : 0<charge d) (l : (solo x d y).length=(solo i d j).length)
    (e : excess (solo x d y)=excess (solo i d j)) :
    solo x d y=solo i d j ∨ solo x d y=(solo i d j).reverse := by
  rcases solo_pair hd l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  exact .inr solo_rev.symm

theorem recover_two (u : W.sum=2) (v : L.sum=2)
    (l : W.length=L.length) (e : excess W=excess L) :
    W=L ∨ W=L.reverse := by
  rcases two_cases u with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩ <;>
    rcases two_cases v with ⟨i,j,rfl⟩|⟨i,b,j,rfl⟩
  · exact solo_equal (by norm_num [charge]) l e
  · exact ((solo_split l).ne e).elim
  · exact ((solo_split l.symm).ne e.symm).elim
  exact split_equal l e

def Normal (W : List ℕ) : Prop :=
  (∃ x y, W=solo x 3 y) ∨ (∃ x a y, W=duo x 2 a 1 y) ∨ ∃ x a b y, W=trio x a b y

theorem normal (h : W.sum=3) : Normal W ∨ Normal W.reverse := by
  rcases three_cases h with ⟨x,y,rfl⟩|⟨x,a,y,p|p⟩|⟨x,a,b,y,rfl⟩
  · exact .inl (.inl ⟨x,y,rfl⟩)
  · exact .inl (.inr (.inl ⟨x,a,y,p⟩))
  · exact .inr (.inr (.inl ⟨x,a,y,by rw [p,List.reverse_reverse]⟩))
  exact .inl (.inr (.inr ⟨x,a,b,y,rfl⟩))

theorem normal_equal (u : Normal W) (v : Normal L)
    (l : W.length=L.length) (e : excess W=excess L) :
    W=L ∨ W=L.reverse := by
  rcases u with ⟨x,y,rfl⟩|⟨x,a,y,rfl⟩|⟨x,a,b,y,rfl⟩ <;>
    rcases v with ⟨i,j,rfl⟩|⟨i,c,j,rfl⟩|⟨i,c,d,j,rfl⟩
  · exact solo_equal (by norm_num [charge]) l e
  · exact ((solo_double l).ne e).elim
  · exact ((solo_trio l).ne e).elim
  · exact ((solo_double l.symm).ne e.symm).elim
  · exact .inl (double_equal l e)
  · exact ((double_trio l).ne e).elim
  · exact ((solo_trio l.symm).ne e.symm).elim
  · exact ((double_trio l.symm).ne e.symm).elim
  exact trio_equal l e

theorem excess_reverse (u : W.sum=3) : excess W.reverse=excess W := by
  have a : W.reverse≠[] := by
    intro e
    have p : W.reverse.sum=W.sum := by simp
    rw [e,List.sum_nil] at p
    omega
  apply excess_eq (k:=0) a (by simp) (by simp)
  exact congrFun ((Radial.readout_iff 0 W.reverse W).mpr (Radial.reverse_output 0 (by omega))) 0

theorem rev_transfer (h : W.reverse=L ∨ W.reverse=L.reverse) :
    W=L ∨ W=L.reverse := by
  rcases h with h|h
  · exact .inr (by simpa using congrArg List.reverse h)
  exact .inl (by simpa using congrArg List.reverse h)

theorem normal_against (u : Normal W) (v : L.sum=3)
    (l : W.length=L.length) (e : excess W=excess L) :
    W=L ∨ W=L.reverse := by
  rcases normal v with h|h
  · exact normal_equal u h l e
  have z := normal_equal u h (by simpa using l) (e.trans (excess_reverse v).symm)
  rw [List.reverse_reverse] at z
  exact z.symm

theorem recover_three (u : W.sum=3) (v : L.sum=3)
    (l : W.length=L.length) (e : excess W=excess L) :
    W=L ∨ W=L.reverse := by
  rcases normal u with h|h
  · exact normal_against h v l e
  exact rev_transfer (normal_against h v (by simpa using l) ((excess_reverse u).trans e))

theorem recover_light (l : W.length=L.length) (z : W.sum≤3) (s : W.sum=L.sum)
    (e : excess W=excess L) : W=L ∨ W=L.reverse := by
  rcases (show W.sum=0 ∨ W.sum=1 ∨ W.sum=2 ∨ W.sum=3 by omega) with u|u|u|u
  · exact .inl ((no_letters u).trans (by rw [l]; exact (no_letters (W:=L) (by omega)).symm))
  · obtain ⟨x,y,rfl⟩ := solo_one u
    obtain ⟨i,j,rfl⟩ := solo_one (W:=L) (by omega)
    exact solo_equal (by norm_num [charge]) l e
  · exact recover_two u (by omega) l e
  exact recover_three u (by omega) l e

theorem bottom_iff (k : ℕ) (h : W.length=n+1) (l : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) :
    readout k W k=readout k L k ↔ W=L ∨ W=L.reverse := by
  constructor
  · have a : W≠[] := by intro p;rw [p,List.length_nil] at h;omega
    exact fun e => recover_light (h.trans l.symm) u v (excess_eq a (h.trans l.symm) v e)
  exact fun e => congrFun ((Radial.spectrum_iff k h l u v).mpr e) k

end
end Hex.Honey.Low
