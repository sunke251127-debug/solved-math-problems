import Patterns.StripCassini
import Patterns.LongSupport

/-! Parameters remaining after the long-word estimate, the first
score and a zero neighbour have been removed. The undelayed row is
indexed by r = j + e, where j is its shortest monomer delay. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer

structure Window where
  m : Model
  p : ℕ
  e : ℕ
  j : ℕ
  s : ℕ
  n : ℕ
  hp : 3 ≤ p
  he : e ≤ 1
  width : m.p=p
  edge : m.boundary=e
  hs : 2 ≤ s
  low : j ≤ s
  high : s ≤ j+1
  hr : 2 ≤ j+e
  enough : s+j+2 ≤ n
  short : n < 2*p*s*(s+1)

namespace Window
variable (w : Window)

def r := w.j+w.e
def c := w.s+1-w.r
def R (i t : ℕ) := row w.m w.p t w.n i 0
def B (i : ℕ) := w.R i (i+w.c-1)
def C := mass w.m w.r
def S := mass w.m (w.r-1)*mass w.m (w.r+1)
def δ := loss w.p w.m.z
def target :=
  w.C^2*((w.s:ℝ)+1)*(w.B (w.r-1)*w.B (w.r+1)) <
    (w.s:ℝ)*w.S*(w.B w.r)^2

theorem boundary : w.m.boundary=0 ∨ w.m.boundary=1 := by
  have := w.he
  rw [w.edge]
  rcases (show w.e=0 ∨ w.e=1 by omega) with h|h <;> simp [h]

theorem ranges : 1 ≤ w.j ∧ 2 ≤ w.r ∧ w.r ≤ w.s+1 ∧ w.c+w.r=w.s+1 ∧ 2 ≤ w.s := by
  have := w.he
  have := w.hr
  have := w.low
  have := w.hs
  unfold c r
  omega

theorem s_pos : 0 < (w.s:ℝ) := by have := w.hs; positivity
theorem n_pos : 0 < (w.n:ℝ) := by have := w.enough; exact_mod_cast (by omega : 0 < w.n)
theorem C_pos : 0 < w.C := mass_pos _ _
theorem S_pos : 0 < w.S := mul_pos (mass_pos _ _) (mass_pos _ _)
theorem loss_floor : 2/15 ≤ w.δ := loss_lower w.m w.p w.hp
theorem loss_pos : 0 < w.δ := lt_of_lt_of_le (by norm_num) w.loss_floor

theorem R_pos (i t : ℕ) (hi : 1 ≤ i) (ht : t+i ≤ w.n+w.e) : 0 < w.R i t := by
  have := w.he
  have := w.hp
  have hh := LongRow.plain_support w.m w.p w.n t i (by omega)
  have hg := LongRow.plain_support w.m w.p w.n t (i-1) (by omega)
  rw [R,row_decomp,if_neg (by omega),w.edge]
  rcases (show w.e=0 ∨ w.e=1 by omega) with h|h
  · rw [h,Nat.cast_zero,zero_mul,add_zero]; exact hh.2.mpr (by omega)
  rw [h,Nat.cast_one,one_mul]
  exact add_pos_of_nonneg_of_pos hh.1 (hg.2.mpr (by omega))

theorem B_pos (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ w.r+1) : 0 < w.B i := by
  apply w.R_pos _ _ hi
  have := w.ranges
  have := w.enough
  unfold r at *
  omega

theorem B_at : w.B w.r=w.R w.r w.s := by
  rw [B,show w.r+w.c-1=w.s by have := w.ranges; omega]

theorem B_next : w.B (w.r+1)=w.R (w.r+1) (w.s+1) := by
  rw [B,show w.r+1+w.c-1=w.s+1 by have := w.ranges; omega]

theorem B_prev : w.B (w.r-1)=w.R (w.r-1) (w.s-1) := by
  rw [B,show w.r-1+w.c-1=w.s-1 by have := w.ranges; omega]

theorem center : 0 < w.R w.r w.s := w.R_pos _ _ (by have := w.ranges; omega)
  (by have := w.enough; unfold r; omega)

theorem right : 0 < w.R (w.r+1) w.s := w.R_pos _ _ (by omega)
  (by have := w.enough; unfold r; omega)

end Window

end Patterns.Weighted.Strip
