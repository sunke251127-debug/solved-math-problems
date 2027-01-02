import Patterns.JointPieces
import Patterns.AxisClosed

/-!
# Rational functions for individual finite centers

Weights are an indeterminate. The polynomials are defined by summing
over the literal words, including repeated and overlapping hits.
We only compare the quotients where their denominators are positive.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Axis Low Switch
open TwoRun (occurrences)

structure Law where
  num : ℚ[X]
  den : ℚ[X]

namespace Law

def value (f : Law) (z : ℝ) : ℝ := aeval z f.num / aeval z f.den

def before (f g : Law) (z : ℝ) : Prop := 0 < aeval z (g.num*f.den - f.num*g.den)

theorem pieces (f g : Law) : Pieces (before f g) := Pieces.positive _

theorem compare {f g : Law} {z : ℝ} (hf : 0 < aeval z f.den) (hg : 0 < aeval z g.den) :
    before f g z ↔ value f z < value g z := by
  rw [before,map_sub,map_mul,map_mul,sub_pos,value,value,div_lt_div_iff₀ hf hg]

end Law

def polySum : ℕ → (List Bool → ℚ[X]) → ℚ[X]
  | 0, f => f []
  | n+1, f => polySum n (fun w => f (false::w)+f (true::w))

theorem sum_value (n : ℕ) (f : List Bool → ℚ[X]) (z : ℝ) :
    aeval z (polySum n f) = sumWords n (fun w => aeval z (f w)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [polySum,ih,sumWords]
    simp only [map_add]

def rowPolynomial (c : Center) (k : ℕ) : ℚ[X] :=
  polySum (c.n-1) fun w =>
    let v := w ++ [true]
    let i := occurrences [c.base,!c.base] v
    let j := occurrences (block c.start (c.a+1) (c.b+1)) v
    if i+j = k then X^j else 0

variable (c : Center) {z : ℝ}

theorem row_value (z : ℝ) (k : ℕ) : aeval z (rowPolynomial c k) = c.row z k := by
  have hn := c.hn
  unfold rowPolynomial Center.row
  cases h : c.n with
  | zero => omega
  | succ n =>
    rw [Nat.add_one_sub_one,sum_value,count]
    simp only [mark,apply_ite (aeval z), map_pow,aeval_X,map_zero]

def centerLaw : Law :=
  ⟨((c.k:ℚ[X])+1)*(rowPolynomial c c.k^2-rowPolynomial c (c.k-1)*rowPolynomial c (c.k+1)),
    rowPolynomial c c.k^2⟩

theorem center_den (hi : 0 < c.row z c.k) : 0 < aeval z (centerLaw c).den := by
  change 0 < aeval z (rowPolynomial c c.k^2)
  rw [map_pow,row_value]
  exact sq_pos_of_pos hi

theorem center_value (hi : 0 < c.row z c.k) : (centerLaw c).value z = c.gap z := by
  simp only [Law.value,centerLaw,map_mul,map_add,map_natCast,map_one,map_pow,map_sub,row_value,
    Center.gap]
  field_simp

def ratioX (P : ℕ) : ℚ[X] := C (1 / (P:ℚ)^2) * X

theorem ratio_value (P : ℕ) (z : ℝ) : aeval z (ratioX P) = z/(P:ℝ)^2 := by
  rw [ratioX,map_mul,aeval_C,aeval_X,map_div₀,map_one,map_pow,map_natCast,one_div,
    div_eq_mul_inv,mul_comm]

def tiling (P : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => 1
  | i+2 => tiling P (i+1) + ratioX P * tiling P i

theorem tiling_value (P j : ℕ) (z : ℝ) : aeval z (tiling P j) = pol (z/(P:ℝ)^2) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [tiling,pol]
    | i+2 => rw [tiling,pol,map_add,map_mul,ratio_value,ih (i+1) (by omega),ih i (by omega)]

def flatLaw (K : ℕ) : Law := ⟨(K:ℚ[X])+1,(K:ℚ[X])+1+1⟩

def oddLaw (P j : ℕ) : Law :=
  ⟨((j:ℚ[X])+1)*(tiling P j^2-((j:ℚ[X])+1)*ratioX P^j),
    ((j:ℚ[X])+1+1)*tiling P j^2⟩

theorem flat_den (K : ℕ) (z : ℝ) : 0 < aeval z (flatLaw K).den := by
  simp only [flatLaw,map_add,map_one,map_natCast]
  positivity

theorem flat_value (K : ℕ) (z : ℝ) : (flatLaw K).value z = scale 1 K := by
  simp only [Law.value,flatLaw,map_add,map_one,map_natCast,scale]

theorem odd_den (P j : ℕ) (hz : 0 ≤ z) : 0 < aeval z (oddLaw P j).den := by
  simp only [oddLaw,map_mul,map_add,map_one,map_natCast,map_pow,tiling_value]
  have := pol_pos (show 0 ≤ z/(P:ℝ)^2 by positivity) j
  positivity

theorem odd_value (P j : ℕ) (hz : 0 ≤ z) :
    (oddLaw P j).value z = oddGap j (z/(P:ℝ)^2) := by
  simp only [Law.value,oddLaw,map_mul,map_sub,map_add,map_one,map_natCast,map_pow,tiling_value,
    ratio_value,oddGap,loss,scale]
  have := pol_pos (show 0 ≤ z/(P:ℝ)^2 by positivity) j
  field_simp

end Patterns.Weighted.Joint
