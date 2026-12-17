import Patterns.DimerSelect

/-! Normalising the single replacement. The identities are
undivided until the final positive rescaling. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open PathSpectrum Polynomial

variable (m : Model) (p : ℕ)

theorem even_batch {s : List ℝ} (he : path (2*s.length)=series s) :
    unmarked p m.z (2*s.length)=batch p m.z s := by
  rw [unmarked,he,batch_eq]

theorem odd_batch {s : List ℝ} (he : path (2*s.length+1)=series s) :
    unmarked p m.z (2*s.length+1)=step p ⊛ batch p m.z s := by
  rw [unmarked,he,batch_plus]

theorem even_previous {a : ℝ} {s : List ℝ} (he : path (2*s.length+2)=series (a::s)) :
    (((2*s.length+1:ℕ):ℝ)+2) • unmarked p m.z (2*s.length+1) =
      step p ⊛ omitOne p m.z (a::s) := by
  have ht := mark_path (a::s) (2*s.length+1) (by simp; omega) he
  rw [show (2*s.length+1+1)%2=0 by omega,Nat.cast_zero,mul_zero,zero_mul,zero_add] at ht
  have hh : C (((2*s.length+1:ℕ):ℝ)+2)*path (2*s.length+1)=PathSpectrum.marked (a::s) := by
    rw [map_add,map_natCast,map_ofNat]; exact ht
  rw [unmarked,← inflate_scale,hh,omit_plus]

theorem odd_previous {s : List ℝ} (he : path (2*s.length+1)=series s) :
    (((2*s.length:ℕ):ℝ)+2) • unmarked p m.z (2*s.length) =
      (2:ℝ) • batch p m.z s+step p ⊛ step p ⊛ omitOne p m.z s := by
  have ht := mark_path s (2*s.length) (by omega) he
  rw [show (2*s.length+1)%2=1 by omega,Nat.cast_one,mul_one] at ht
  have hh : C (((2*s.length:ℕ):ℝ)+2)*path (2*s.length)=
      C 2*series s+PathSpectrum.marked s := by
    rw [map_add,map_natCast,map_ofNat]; exact ht
  rw [unmarked,← inflate_scale,hh,inflate_add,inflate_scale,batch_eq,omit_full]

theorem boundary_even (hb : m.boundary=1) {a : ℝ} {s : List ℝ}
    (hs : InRange (a::s)) (he : path (2*s.length+2)=series (a::s)) :
    Hull (Pick p m.z (a::s)) (tiles m p 0 (2*s.length+2)) := by
  have ht := mark_total (a::s) (2*s.length+1) (by simp; omega) he
  rw [show (2*s.length+1+1)%2=0 by omega,Nat.cast_zero,mul_zero,zero_add] at ht
  have hh : unmarked p m.z (2*s.length+2)=batch p m.z (a::s) := by
    rw [show 2*s.length+2=2*(a::s).length by simp; omega]
    exact even_batch m p (by simpa [Nat.mul_succ] using he)
  refine Hull.unscale (by positivity : (0:ℝ) < ((2*s.length+1:ℕ):ℝ)+2) ?_
  rw [boundary_tiling p m (2*s.length+1),hb,one_smul,hh,smul_add,
    ← right_scale,even_previous m p he,ht,← Length.assoc]
  exact selection_hull p m.z hs

theorem boundary_odd (hb : m.boundary=1) {s : List ℝ}
    (hs : InRange s) (he : path (2*s.length+1)=series s) :
    Hull (PickOdd p m.z s) (tiles m p 0 (2*s.length+1)) := by
  have ht := mark_total s (2*s.length) (by omega) he
  rw [show (2*s.length+1)%2=1 by omega,Nat.cast_one,mul_one] at ht
  refine Hull.unscale (by positivity : (0:ℝ) < ((2*s.length:ℕ):ℝ)+2) ?_
  rw [boundary_tiling,hb,one_smul,odd_batch m p he,smul_add,← right_scale _ unitPart,
    odd_previous m p he,ht,Length.add_right,right_scale]
  convert odd_selection p m.z hs using 1
  rw [selections,altered,Length.add_left,Length.add_right,right_scale,Length.assoc unitPart,
    Length.swap (step p) unitPart,totalMark]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Patterns.Weighted.Dimer
