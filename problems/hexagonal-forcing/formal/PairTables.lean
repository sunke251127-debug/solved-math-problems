import WordMass

/-! Decode the four joint polynomials at orders nine and ten with no
degree cut-off. The displayed lists begin at the minimum forcing number. -/
namespace Hex.Honey.Charge
open Frontier Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "X₀" => (X : ℕ[X])

def evaluateList {R : Type} [CommSemiring R] (z : R) : List ℕ → R
  | [] => 0
  | x::L => (x:R)+z*evaluateList z L

def shifted (k : ℕ) (L : List ℕ) (j : ℕ) : ℕ := if k≤j then Poly.atD L (j-k) else 0

theorem evaluate_coeff (L : List ℕ) (j : ℕ) :
    (evaluateList X₀ L).coeff j=Poly.atD L j := by
  induction L generalizing j with
  | nil => simp [evaluateList,Poly.atD]
  | cons x L ih =>
    rw [evaluateList,coeff_add,coeff_natCast_ite]
    cases j with
    | zero => simp [Poly.atD]
    | succ j => simp [Poly.atD,ih]

theorem table_of_series {W L : List ℕ} (k : ℕ)
    (h : series X₀ W=evaluateList X₀ L) : readout k W=shifted k L := by
  funext j
  rw [readout,h,coeff_X_pow_mul',evaluate_coeff,shifted]

def list20 : List ℕ := [2208,11104,24952,31792,24088,10592,2504,272,8]

theorem read20 (k : ℕ) : readout k [2,0]=shifted k list20 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list20]
  ring

def list11 : List ℕ := [2280,11424,25472,32032,23760,10080,2240,224,8]

theorem read11 (k : ℕ) : readout k [1,1]=shifted k list11 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list11]
  ring

def list30 : List ℕ := [4480,22496,50392,63856,47928,20704,4712,464,8]

theorem read30 (k : ℕ) : readout k [3,0]=shifted k list30 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list30]
  ring

def list21 : List ℕ := [4696,23456,51952,64576,46944,19168,3920,320,8]

theorem read21 (k : ℕ) : readout k [2,1]=shifted k list21 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list21]
  ring

theorem two_nine : readout 9 [2,0]≠readout 9 [1,1] := by
  intro h
  have a := congrFun h 9
  rw [word_bottom,word_bottom] at a
  exact (by decide : series (0:ℕ) [2,0] ≠ series (0:ℕ) [1,1]) a

theorem two_ten : readout 10 [3,0]≠readout 10 [2,1] := by
  intro h
  have a := congrFun h 10
  rw [word_bottom,word_bottom] at a
  exact (by decide : series (0:ℕ) [3,0] ≠ series (0:ℕ) [2,1]) a

end Hex.Honey.Charge
