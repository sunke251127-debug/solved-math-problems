import PairTables

/-! The three possible full coefficient lists at orders eleven
and twelve. Indices begin at k, with zeros outside the list. -/
namespace Hex.Honey.Charge
open Frontier Polynomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "X₀" => (X : ℕ[X])

def list000 : List ℕ := [17920,145664,558528,1327040,2161760,2528160,2165248,1364480,629440,209728,49216,7744,736,32]

theorem read000 (k : ℕ) : readout k [0,0,0]=shifted k list000 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list000]
  ring

def list100 : List ℕ := [38112,308512,1174816,2764064,4443616,5106656,4273344,2610880,1155488,364256,79392,11296,928,32]

theorem read100 (k : ℕ) : readout k [1,0,0]=shifted k list100 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list100]
  ring

def list010 : List ℕ := [37888,307712,1175424,2772096,4461792,5125024,4276864,2597504,1137600,352832,75264,10496,864,32]

theorem read010 (k : ℕ) : readout k [0,1,0]=shifted k list010 := by
  apply table_of_series
  norm_num [series,journey,finish,grow,gain,stride,seed,evaluateList,list010]
  ring

theorem two_twelve : readout 12 [1,0,0] ≠ readout 12 [0,1,0] := by
  intro h
  have a := congrFun h 12
  rw [word_bottom,word_bottom] at a
  exact (by decide : series (0:ℕ) [1,0,0] ≠ series (0:ℕ) [0,1,0]) a

end Hex.Honey.Charge
