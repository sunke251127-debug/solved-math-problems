import Patterns.DimerActivity

/-! The path polynomial gives the unmarked row, with the
exceptional first slot separated as one lower path. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open PathSpectrum

def unmarked (p : ℕ) (z : ℝ) (j : ℕ) := inflate p z j (path j)

def batch (p : ℕ) (z : ℝ) : List ℝ → Coeffs
  | [] => parts unitPart 0
  | a::s => pair p (a*z) ⊛ batch p z s

def omitOne (p : ℕ) (z : ℝ) : List ℝ → Coeffs
  | [] => 0
  | a::s => (4-a) • batch p z s+pair p (a*z) ⊛ omitOne p z s

variable (p : ℕ) (z : ℝ)

theorem unmarked_zero : unmarked p z 0=parts unitPart 0 := by
  rw [unmarked,path,inflate_one]
  rfl

theorem unmarked_one : unmarked p z 1=step p := by
  rw [unmarked,path,inflate_one,parts_one]

theorem unmarked_next (n : ℕ) :
    unmarked p z (n+2)=step p ⊛ unmarked p z (n+1)+z • (domino p ⊛ unmarked p z n) := by
  rw [unmarked,path,inflate_add,inflate_X,inflate_step _ _ _ (path_degree _),scale_product]
  rfl

theorem tiled_bare {Z : ℝ} (m : Model Z) (n : ℕ) : tiles (bare m) p 0 n=unmarked p m.z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [tiles,unmarked_zero]
    | 1 => rw [tiles,identity_right,unmarked_one]; simp [Avoid.edge,bare]
    | n+2 =>
      rw [tiles,unmarked_next,ih (n+1) (by omega),ih n (by omega)]
      rfl

theorem boundary_tiling {Z : ℝ} (m : Model Z) (n : ℕ) :
    tiles m p 0 (n+1)=unmarked p m.z (n+1)+m.boundary • (unitPart ⊛ unmarked p m.z n) := by
  rw [← tiled_bare p m,← tiled_bare p m,extra]
  funext i
  cases i with
  | zero =>
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tiles_zero,tiles_zero,
      (tiles_free (bare m) p 1 n).zero (by omega),mul_zero,zero_add]
  | succ i =>
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      tiles_at m p n _ _ (by omega),tiles_at (bare m) p n 0 _ (by omega),
      tiles_at (bare m) p n 1 _ (by omega),row_decomp m]
    simp [plain]

theorem batch_eq (s : List ℝ) :
    inflate p z (2*s.length) (series s)=batch p z s := by
  induction s with
  | nil =>
    rw [series,inflate_one,batch]
    rfl
  | cons a s ih =>
    rw [series,batch,List.length_cons,Nat.mul_succ,
      inflate_factor _ _ _ _ ((series_degree _).trans (by omega)),ih]

theorem batch_plus (s : List ℝ) :
    inflate p z (2*s.length+1) (series s)=step p ⊛ batch p z s := by
  rw [inflate_step _ _ _ ((series_degree _).trans (by omega)),batch_eq]

theorem zero_right (X : Coeffs) : X ⊛ 0=0 := by
  funext i
  simp [convolve]

theorem omit_eq (a : ℝ) (s : List ℝ) :
    inflate p z (2*s.length) (PathSpectrum.marked (a::s))=omitOne p z (a::s) := by
  induction s generalizing a with
  | nil =>
    rw [PathSpectrum.marked,PathSpectrum.marked,omitOne,omitOne,inflate_add,inflate_scale,batch_eq]
    simp [inflate_zero,zero_right]
  | cons b s ih =>
    rw [PathSpectrum.marked,omitOne,inflate_add,inflate_scale,batch_eq,List.length_cons,Nat.mul_succ,
      inflate_factor _ _ _ _ ((marked_degree _ _).trans (by omega)),ih]

theorem omit_plus (a : ℝ) (s : List ℝ) :
    inflate p z (2*s.length+1) (PathSpectrum.marked (a::s))=step p ⊛ omitOne p z (a::s) := by
  rw [inflate_step _ _ _ ((marked_degree _ _).trans (by omega)),omit_eq]

theorem omit_full (s : List ℝ) :
    inflate p z (2*s.length) (PathSpectrum.marked s)=step p ⊛ step p ⊛ omitOne p z s := by
  cases s with
  | nil => rw [PathSpectrum.marked,inflate_zero,omitOne]; simp [zero_right]
  | cons a s =>
    rw [List.length_cons,Nat.mul_succ,inflate_step _ _ (2*s.length+1)
      ((marked_degree _ _).trans (by omega)),omit_plus]

end Patterns.Weighted.Dimer
