import EditCode.ProfileCensus

namespace EditCode.ProfileCensus

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

def fixedBlock (k a b : Nat) : List Corners :=
  (block k a b).filter fun p => decide (representative p = p)

def fixedProfiles (k : Nat) : List Corners :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b => fixedBlock k a b

private def closure (a b : Nat) : Bool :=
  (cornerBlock a b).all fun p =>
    let k := matrixPeak p.matrix
    let r := representative p
    if 4 ≤ k ∧ k ≤ 7 ∧ allowed p k = true then
      decide (r.a < 8 ∧ r.b < 8 ∧ r.c < 8 ∧ r.d < 8 ∧ allowed r k = true ∧ representative r = r)
    else true

private theorem eight : List.range 8 = [0,1,2,3,4,5,6,7] := rfl

private theorem b00 :
    (block 4 0 0).length = 0 ∧
    (block 5 0 0).length = 0 ∧
    (block 6 0 0).length = 0 ∧
    (block 7 0 0).length = 0 ∧
    (fixedBlock 4 0 0).length = 0 ∧
    (fixedBlock 5 0 0).length = 0 ∧
    (fixedBlock 6 0 0).length = 0 ∧
    (fixedBlock 7 0 0).length = 0 ∧
    closure 0 0 = true := by decide +kernel

private theorem b01 :
    (block 4 0 1).length = 0 ∧
    (block 5 0 1).length = 0 ∧
    (block 6 0 1).length = 0 ∧
    (block 7 0 1).length = 0 ∧
    (fixedBlock 4 0 1).length = 0 ∧
    (fixedBlock 5 0 1).length = 0 ∧
    (fixedBlock 6 0 1).length = 0 ∧
    (fixedBlock 7 0 1).length = 0 ∧
    closure 0 1 = true := by decide +kernel

private theorem b02 :
    (block 4 0 2).length = 0 ∧
    (block 5 0 2).length = 0 ∧
    (block 6 0 2).length = 0 ∧
    (block 7 0 2).length = 0 ∧
    (fixedBlock 4 0 2).length = 0 ∧
    (fixedBlock 5 0 2).length = 0 ∧
    (fixedBlock 6 0 2).length = 0 ∧
    (fixedBlock 7 0 2).length = 0 ∧
    closure 0 2 = true := by decide +kernel

private theorem b03 :
    (block 4 0 3).length = 0 ∧
    (block 5 0 3).length = 0 ∧
    (block 6 0 3).length = 0 ∧
    (block 7 0 3).length = 0 ∧
    (fixedBlock 4 0 3).length = 0 ∧
    (fixedBlock 5 0 3).length = 0 ∧
    (fixedBlock 6 0 3).length = 0 ∧
    (fixedBlock 7 0 3).length = 0 ∧
    closure 0 3 = true := by decide +kernel

private theorem b04 :
    (block 4 0 4).length = 0 ∧
    (block 5 0 4).length = 0 ∧
    (block 6 0 4).length = 0 ∧
    (block 7 0 4).length = 0 ∧
    (fixedBlock 4 0 4).length = 0 ∧
    (fixedBlock 5 0 4).length = 0 ∧
    (fixedBlock 6 0 4).length = 0 ∧
    (fixedBlock 7 0 4).length = 0 ∧
    closure 0 4 = true := by decide +kernel

private theorem b05 :
    (block 4 0 5).length = 0 ∧
    (block 5 0 5).length = 0 ∧
    (block 6 0 5).length = 0 ∧
    (block 7 0 5).length = 18 ∧
    (fixedBlock 4 0 5).length = 0 ∧
    (fixedBlock 5 0 5).length = 0 ∧
    (fixedBlock 6 0 5).length = 0 ∧
    (fixedBlock 7 0 5).length = 18 ∧
    closure 0 5 = true := by decide +kernel

private theorem b06 :
    (block 4 0 6).length = 0 ∧
    (block 5 0 6).length = 0 ∧
    (block 6 0 6).length = 7 ∧
    (block 7 0 6).length = 12 ∧
    (fixedBlock 4 0 6).length = 0 ∧
    (fixedBlock 5 0 6).length = 0 ∧
    (fixedBlock 6 0 6).length = 7 ∧
    (fixedBlock 7 0 6).length = 0 ∧
    closure 0 6 = true := by decide +kernel

private theorem b07 :
    (block 4 0 7).length = 0 ∧
    (block 5 0 7).length = 0 ∧
    (block 6 0 7).length = 0 ∧
    (block 7 0 7).length = 18 ∧
    (fixedBlock 4 0 7).length = 0 ∧
    (fixedBlock 5 0 7).length = 0 ∧
    (fixedBlock 6 0 7).length = 0 ∧
    (fixedBlock 7 0 7).length = 0 ∧
    closure 0 7 = true := by decide +kernel

private theorem b10 :
    (block 4 1 0).length = 0 ∧
    (block 5 1 0).length = 0 ∧
    (block 6 1 0).length = 0 ∧
    (block 7 1 0).length = 0 ∧
    (fixedBlock 4 1 0).length = 0 ∧
    (fixedBlock 5 1 0).length = 0 ∧
    (fixedBlock 6 1 0).length = 0 ∧
    (fixedBlock 7 1 0).length = 0 ∧
    closure 1 0 = true := by decide +kernel

private theorem b11 :
    (block 4 1 1).length = 0 ∧
    (block 5 1 1).length = 0 ∧
    (block 6 1 1).length = 0 ∧
    (block 7 1 1).length = 0 ∧
    (fixedBlock 4 1 1).length = 0 ∧
    (fixedBlock 5 1 1).length = 0 ∧
    (fixedBlock 6 1 1).length = 0 ∧
    (fixedBlock 7 1 1).length = 0 ∧
    closure 1 1 = true := by decide +kernel

private theorem b12 :
    (block 4 1 2).length = 0 ∧
    (block 5 1 2).length = 0 ∧
    (block 6 1 2).length = 0 ∧
    (block 7 1 2).length = 0 ∧
    (fixedBlock 4 1 2).length = 0 ∧
    (fixedBlock 5 1 2).length = 0 ∧
    (fixedBlock 6 1 2).length = 0 ∧
    (fixedBlock 7 1 2).length = 0 ∧
    closure 1 2 = true := by decide +kernel

private theorem b13 :
    (block 4 1 3).length = 0 ∧
    (block 5 1 3).length = 0 ∧
    (block 6 1 3).length = 0 ∧
    (block 7 1 3).length = 0 ∧
    (fixedBlock 4 1 3).length = 0 ∧
    (fixedBlock 5 1 3).length = 0 ∧
    (fixedBlock 6 1 3).length = 0 ∧
    (fixedBlock 7 1 3).length = 0 ∧
    closure 1 3 = true := by decide +kernel

private theorem b14 :
    (block 4 1 4).length = 0 ∧
    (block 5 1 4).length = 0 ∧
    (block 6 1 4).length = 0 ∧
    (block 7 1 4).length = 22 ∧
    (fixedBlock 4 1 4).length = 0 ∧
    (fixedBlock 5 1 4).length = 0 ∧
    (fixedBlock 6 1 4).length = 0 ∧
    (fixedBlock 7 1 4).length = 19 ∧
    closure 1 4 = true := by decide +kernel

private theorem b15 :
    (block 4 1 5).length = 0 ∧
    (block 5 1 5).length = 0 ∧
    (block 6 1 5).length = 12 ∧
    (block 7 1 5).length = 14 ∧
    (fixedBlock 4 1 5).length = 0 ∧
    (fixedBlock 5 1 5).length = 0 ∧
    (fixedBlock 6 1 5).length = 11 ∧
    (fixedBlock 7 1 5).length = 1 ∧
    closure 1 5 = true := by decide +kernel

private theorem b16 :
    (block 4 1 6).length = 0 ∧
    (block 5 1 6).length = 0 ∧
    (block 6 1 6).length = 12 ∧
    (block 7 1 6).length = 14 ∧
    (fixedBlock 4 1 6).length = 0 ∧
    (fixedBlock 5 1 6).length = 0 ∧
    (fixedBlock 6 1 6).length = 0 ∧
    (fixedBlock 7 1 6).length = 0 ∧
    closure 1 6 = true := by decide +kernel

private theorem b17 :
    (block 4 1 7).length = 0 ∧
    (block 5 1 7).length = 0 ∧
    (block 6 1 7).length = 0 ∧
    (block 7 1 7).length = 22 ∧
    (fixedBlock 4 1 7).length = 0 ∧
    (fixedBlock 5 1 7).length = 0 ∧
    (fixedBlock 6 1 7).length = 0 ∧
    (fixedBlock 7 1 7).length = 0 ∧
    closure 1 7 = true := by decide +kernel

private theorem b20 :
    (block 4 2 0).length = 0 ∧
    (block 5 2 0).length = 0 ∧
    (block 6 2 0).length = 0 ∧
    (block 7 2 0).length = 0 ∧
    (fixedBlock 4 2 0).length = 0 ∧
    (fixedBlock 5 2 0).length = 0 ∧
    (fixedBlock 6 2 0).length = 0 ∧
    (fixedBlock 7 2 0).length = 0 ∧
    closure 2 0 = true := by decide +kernel

private theorem b21 :
    (block 4 2 1).length = 0 ∧
    (block 5 2 1).length = 0 ∧
    (block 6 2 1).length = 0 ∧
    (block 7 2 1).length = 0 ∧
    (fixedBlock 4 2 1).length = 0 ∧
    (fixedBlock 5 2 1).length = 0 ∧
    (fixedBlock 6 2 1).length = 0 ∧
    (fixedBlock 7 2 1).length = 0 ∧
    closure 2 1 = true := by decide +kernel

private theorem b22 :
    (block 4 2 2).length = 0 ∧
    (block 5 2 2).length = 0 ∧
    (block 6 2 2).length = 0 ∧
    (block 7 2 2).length = 0 ∧
    (fixedBlock 4 2 2).length = 0 ∧
    (fixedBlock 5 2 2).length = 0 ∧
    (fixedBlock 6 2 2).length = 0 ∧
    (fixedBlock 7 2 2).length = 0 ∧
    closure 2 2 = true := by decide +kernel

private theorem b23 :
    (block 4 2 3).length = 0 ∧
    (block 5 2 3).length = 0 ∧
    (block 6 2 3).length = 0 ∧
    (block 7 2 3).length = 24 ∧
    (fixedBlock 4 2 3).length = 0 ∧
    (fixedBlock 5 2 3).length = 0 ∧
    (fixedBlock 6 2 3).length = 0 ∧
    (fixedBlock 7 2 3).length = 17 ∧
    closure 2 3 = true := by decide +kernel

private theorem b24 :
    (block 4 2 4).length = 0 ∧
    (block 5 2 4).length = 0 ∧
    (block 6 2 4).length = 15 ∧
    (block 7 2 4).length = 14 ∧
    (fixedBlock 4 2 4).length = 0 ∧
    (fixedBlock 5 2 4).length = 0 ∧
    (fixedBlock 6 2 4).length = 12 ∧
    (fixedBlock 7 2 4).length = 2 ∧
    closure 2 4 = true := by decide +kernel

private theorem b25 :
    (block 4 2 5).length = 0 ∧
    (block 5 2 5).length = 4 ∧
    (block 6 2 5).length = 12 ∧
    (block 7 2 5).length = 18 ∧
    (fixedBlock 4 2 5).length = 0 ∧
    (fixedBlock 5 2 5).length = 4 ∧
    (fixedBlock 6 2 5).length = 1 ∧
    (fixedBlock 7 2 5).length = 1 ∧
    closure 2 5 = true := by decide +kernel

private theorem b26 :
    (block 4 2 6).length = 0 ∧
    (block 5 2 6).length = 0 ∧
    (block 6 2 6).length = 15 ∧
    (block 7 2 6).length = 14 ∧
    (fixedBlock 4 2 6).length = 0 ∧
    (fixedBlock 5 2 6).length = 0 ∧
    (fixedBlock 6 2 6).length = 0 ∧
    (fixedBlock 7 2 6).length = 0 ∧
    closure 2 6 = true := by decide +kernel

private theorem b27 :
    (block 4 2 7).length = 0 ∧
    (block 5 2 7).length = 0 ∧
    (block 6 2 7).length = 0 ∧
    (block 7 2 7).length = 24 ∧
    (fixedBlock 4 2 7).length = 0 ∧
    (fixedBlock 5 2 7).length = 0 ∧
    (fixedBlock 6 2 7).length = 0 ∧
    (fixedBlock 7 2 7).length = 0 ∧
    closure 2 7 = true := by decide +kernel

private theorem b30 :
    (block 4 3 0).length = 0 ∧
    (block 5 3 0).length = 0 ∧
    (block 6 3 0).length = 0 ∧
    (block 7 3 0).length = 0 ∧
    (fixedBlock 4 3 0).length = 0 ∧
    (fixedBlock 5 3 0).length = 0 ∧
    (fixedBlock 6 3 0).length = 0 ∧
    (fixedBlock 7 3 0).length = 0 ∧
    closure 3 0 = true := by decide +kernel

private theorem b31 :
    (block 4 3 1).length = 0 ∧
    (block 5 3 1).length = 0 ∧
    (block 6 3 1).length = 0 ∧
    (block 7 3 1).length = 0 ∧
    (fixedBlock 4 3 1).length = 0 ∧
    (fixedBlock 5 3 1).length = 0 ∧
    (fixedBlock 6 3 1).length = 0 ∧
    (fixedBlock 7 3 1).length = 0 ∧
    closure 3 1 = true := by decide +kernel

private theorem b32 :
    (block 4 3 2).length = 0 ∧
    (block 5 3 2).length = 0 ∧
    (block 6 3 2).length = 0 ∧
    (block 7 3 2).length = 24 ∧
    (fixedBlock 4 3 2).length = 0 ∧
    (fixedBlock 5 3 2).length = 0 ∧
    (fixedBlock 6 3 2).length = 0 ∧
    (fixedBlock 7 3 2).length = 12 ∧
    closure 3 2 = true := by decide +kernel

private theorem b33 :
    (block 4 3 3).length = 0 ∧
    (block 5 3 3).length = 0 ∧
    (block 6 3 3).length = 16 ∧
    (block 7 3 3).length = 14 ∧
    (fixedBlock 4 3 3).length = 0 ∧
    (fixedBlock 5 3 3).length = 0 ∧
    (fixedBlock 6 3 3).length = 10 ∧
    (fixedBlock 7 3 3).length = 3 ∧
    closure 3 3 = true := by decide +kernel

private theorem b34 :
    (block 4 3 4).length = 0 ∧
    (block 5 3 4).length = 6 ∧
    (block 6 3 4).length = 12 ∧
    (block 7 3 4).length = 18 ∧
    (fixedBlock 4 3 4).length = 0 ∧
    (fixedBlock 5 3 4).length = 5 ∧
    (fixedBlock 6 3 4).length = 2 ∧
    (fixedBlock 7 3 4).length = 2 ∧
    closure 3 4 = true := by decide +kernel

private theorem b35 :
    (block 4 3 5).length = 0 ∧
    (block 5 3 5).length = 6 ∧
    (block 6 3 5).length = 12 ∧
    (block 7 3 5).length = 18 ∧
    (fixedBlock 4 3 5).length = 0 ∧
    (fixedBlock 5 3 5).length = 0 ∧
    (fixedBlock 6 3 5).length = 0 ∧
    (fixedBlock 7 3 5).length = 0 ∧
    closure 3 5 = true := by decide +kernel

private theorem b36 :
    (block 4 3 6).length = 0 ∧
    (block 5 3 6).length = 0 ∧
    (block 6 3 6).length = 16 ∧
    (block 7 3 6).length = 14 ∧
    (fixedBlock 4 3 6).length = 0 ∧
    (fixedBlock 5 3 6).length = 0 ∧
    (fixedBlock 6 3 6).length = 0 ∧
    (fixedBlock 7 3 6).length = 0 ∧
    closure 3 6 = true := by decide +kernel

private theorem b37 :
    (block 4 3 7).length = 0 ∧
    (block 5 3 7).length = 0 ∧
    (block 6 3 7).length = 0 ∧
    (block 7 3 7).length = 24 ∧
    (fixedBlock 4 3 7).length = 0 ∧
    (fixedBlock 5 3 7).length = 0 ∧
    (fixedBlock 6 3 7).length = 0 ∧
    (fixedBlock 7 3 7).length = 0 ∧
    closure 3 7 = true := by decide +kernel

private theorem b40 :
    (block 4 4 0).length = 0 ∧
    (block 5 4 0).length = 0 ∧
    (block 6 4 0).length = 0 ∧
    (block 7 4 0).length = 0 ∧
    (fixedBlock 4 4 0).length = 0 ∧
    (fixedBlock 5 4 0).length = 0 ∧
    (fixedBlock 6 4 0).length = 0 ∧
    (fixedBlock 7 4 0).length = 0 ∧
    closure 4 0 = true := by decide +kernel

private theorem b41 :
    (block 4 4 1).length = 0 ∧
    (block 5 4 1).length = 0 ∧
    (block 6 4 1).length = 0 ∧
    (block 7 4 1).length = 22 ∧
    (fixedBlock 4 4 1).length = 0 ∧
    (fixedBlock 5 4 1).length = 0 ∧
    (fixedBlock 6 4 1).length = 0 ∧
    (fixedBlock 7 4 1).length = 7 ∧
    closure 4 1 = true := by decide +kernel

private theorem b42 :
    (block 4 4 2).length = 0 ∧
    (block 5 4 2).length = 0 ∧
    (block 6 4 2).length = 15 ∧
    (block 7 4 2).length = 14 ∧
    (fixedBlock 4 4 2).length = 0 ∧
    (fixedBlock 5 4 2).length = 0 ∧
    (fixedBlock 6 4 2).length = 6 ∧
    (fixedBlock 7 4 2).length = 3 ∧
    closure 4 2 = true := by decide +kernel

private theorem b43 :
    (block 4 4 3).length = 0 ∧
    (block 5 4 3).length = 6 ∧
    (block 6 4 3).length = 12 ∧
    (block 7 4 3).length = 18 ∧
    (fixedBlock 4 4 3).length = 0 ∧
    (fixedBlock 5 4 3).length = 3 ∧
    (fixedBlock 6 4 3).length = 3 ∧
    (fixedBlock 7 4 3).length = 3 ∧
    closure 4 3 = true := by decide +kernel

private theorem b44 :
    (block 4 4 4).length = 1 ∧
    (block 5 4 4).length = 6 ∧
    (block 6 4 4).length = 12 ∧
    (block 7 4 4).length = 18 ∧
    (fixedBlock 4 4 4).length = 1 ∧
    (fixedBlock 5 4 4).length = 1 ∧
    (fixedBlock 6 4 4).length = 1 ∧
    (fixedBlock 7 4 4).length = 1 ∧
    closure 4 4 = true := by decide +kernel

private theorem b45 :
    (block 4 4 5).length = 0 ∧
    (block 5 4 5).length = 6 ∧
    (block 6 4 5).length = 12 ∧
    (block 7 4 5).length = 18 ∧
    (fixedBlock 4 4 5).length = 0 ∧
    (fixedBlock 5 4 5).length = 0 ∧
    (fixedBlock 6 4 5).length = 0 ∧
    (fixedBlock 7 4 5).length = 0 ∧
    closure 4 5 = true := by decide +kernel

private theorem b46 :
    (block 4 4 6).length = 0 ∧
    (block 5 4 6).length = 0 ∧
    (block 6 4 6).length = 15 ∧
    (block 7 4 6).length = 14 ∧
    (fixedBlock 4 4 6).length = 0 ∧
    (fixedBlock 5 4 6).length = 0 ∧
    (fixedBlock 6 4 6).length = 0 ∧
    (fixedBlock 7 4 6).length = 0 ∧
    closure 4 6 = true := by decide +kernel

private theorem b47 :
    (block 4 4 7).length = 0 ∧
    (block 5 4 7).length = 0 ∧
    (block 6 4 7).length = 0 ∧
    (block 7 4 7).length = 22 ∧
    (fixedBlock 4 4 7).length = 0 ∧
    (fixedBlock 5 4 7).length = 0 ∧
    (fixedBlock 6 4 7).length = 0 ∧
    (fixedBlock 7 4 7).length = 0 ∧
    closure 4 7 = true := by decide +kernel

private theorem b50 :
    (block 4 5 0).length = 0 ∧
    (block 5 5 0).length = 0 ∧
    (block 6 5 0).length = 0 ∧
    (block 7 5 0).length = 18 ∧
    (fixedBlock 4 5 0).length = 0 ∧
    (fixedBlock 5 5 0).length = 0 ∧
    (fixedBlock 6 5 0).length = 0 ∧
    (fixedBlock 7 5 0).length = 3 ∧
    closure 5 0 = true := by decide +kernel

private theorem b51 :
    (block 4 5 1).length = 0 ∧
    (block 5 5 1).length = 0 ∧
    (block 6 5 1).length = 12 ∧
    (block 7 5 1).length = 14 ∧
    (fixedBlock 4 5 1).length = 0 ∧
    (fixedBlock 5 5 1).length = 0 ∧
    (fixedBlock 6 5 1).length = 3 ∧
    (fixedBlock 7 5 1).length = 2 ∧
    closure 5 1 = true := by decide +kernel

private theorem b52 :
    (block 4 5 2).length = 0 ∧
    (block 5 5 2).length = 4 ∧
    (block 6 5 2).length = 12 ∧
    (block 7 5 2).length = 18 ∧
    (fixedBlock 4 5 2).length = 0 ∧
    (fixedBlock 5 5 2).length = 1 ∧
    (fixedBlock 6 5 2).length = 2 ∧
    (fixedBlock 7 5 2).length = 3 ∧
    closure 5 2 = true := by decide +kernel

private theorem b53 :
    (block 4 5 3).length = 0 ∧
    (block 5 5 3).length = 6 ∧
    (block 6 5 3).length = 12 ∧
    (block 7 5 3).length = 18 ∧
    (fixedBlock 4 5 3).length = 0 ∧
    (fixedBlock 5 5 3).length = 1 ∧
    (fixedBlock 6 5 3).length = 2 ∧
    (fixedBlock 7 5 3).length = 2 ∧
    closure 5 3 = true := by decide +kernel

private theorem b54 :
    (block 4 5 4).length = 0 ∧
    (block 5 5 4).length = 6 ∧
    (block 6 5 4).length = 12 ∧
    (block 7 5 4).length = 18 ∧
    (fixedBlock 4 5 4).length = 0 ∧
    (fixedBlock 5 5 4).length = 0 ∧
    (fixedBlock 6 5 4).length = 0 ∧
    (fixedBlock 7 5 4).length = 0 ∧
    closure 5 4 = true := by decide +kernel

private theorem b55 :
    (block 4 5 5).length = 0 ∧
    (block 5 5 5).length = 4 ∧
    (block 6 5 5).length = 12 ∧
    (block 7 5 5).length = 18 ∧
    (fixedBlock 4 5 5).length = 0 ∧
    (fixedBlock 5 5 5).length = 0 ∧
    (fixedBlock 6 5 5).length = 0 ∧
    (fixedBlock 7 5 5).length = 0 ∧
    closure 5 5 = true := by decide +kernel

private theorem b56 :
    (block 4 5 6).length = 0 ∧
    (block 5 5 6).length = 0 ∧
    (block 6 5 6).length = 12 ∧
    (block 7 5 6).length = 14 ∧
    (fixedBlock 4 5 6).length = 0 ∧
    (fixedBlock 5 5 6).length = 0 ∧
    (fixedBlock 6 5 6).length = 0 ∧
    (fixedBlock 7 5 6).length = 0 ∧
    closure 5 6 = true := by decide +kernel

private theorem b57 :
    (block 4 5 7).length = 0 ∧
    (block 5 5 7).length = 0 ∧
    (block 6 5 7).length = 0 ∧
    (block 7 5 7).length = 18 ∧
    (fixedBlock 4 5 7).length = 0 ∧
    (fixedBlock 5 5 7).length = 0 ∧
    (fixedBlock 6 5 7).length = 0 ∧
    (fixedBlock 7 5 7).length = 0 ∧
    closure 5 7 = true := by decide +kernel

private theorem b60 :
    (block 4 6 0).length = 0 ∧
    (block 5 6 0).length = 0 ∧
    (block 6 6 0).length = 7 ∧
    (block 7 6 0).length = 12 ∧
    (fixedBlock 4 6 0).length = 0 ∧
    (fixedBlock 5 6 0).length = 0 ∧
    (fixedBlock 6 6 0).length = 1 ∧
    (fixedBlock 7 6 0).length = 1 ∧
    closure 6 0 = true := by decide +kernel

private theorem b61 :
    (block 4 6 1).length = 0 ∧
    (block 5 6 1).length = 0 ∧
    (block 6 6 1).length = 12 ∧
    (block 7 6 1).length = 14 ∧
    (fixedBlock 4 6 1).length = 0 ∧
    (fixedBlock 5 6 1).length = 0 ∧
    (fixedBlock 6 6 1).length = 1 ∧
    (fixedBlock 7 6 1).length = 2 ∧
    closure 6 1 = true := by decide +kernel

private theorem b62 :
    (block 4 6 2).length = 0 ∧
    (block 5 6 2).length = 0 ∧
    (block 6 6 2).length = 15 ∧
    (block 7 6 2).length = 14 ∧
    (fixedBlock 4 6 2).length = 0 ∧
    (fixedBlock 5 6 2).length = 0 ∧
    (fixedBlock 6 6 2).length = 1 ∧
    (fixedBlock 7 6 2).length = 2 ∧
    closure 6 2 = true := by decide +kernel

private theorem b63 :
    (block 4 6 3).length = 0 ∧
    (block 5 6 3).length = 0 ∧
    (block 6 6 3).length = 16 ∧
    (block 7 6 3).length = 14 ∧
    (fixedBlock 4 6 3).length = 0 ∧
    (fixedBlock 5 6 3).length = 0 ∧
    (fixedBlock 6 6 3).length = 1 ∧
    (fixedBlock 7 6 3).length = 1 ∧
    closure 6 3 = true := by decide +kernel

private theorem b64 :
    (block 4 6 4).length = 0 ∧
    (block 5 6 4).length = 0 ∧
    (block 6 6 4).length = 15 ∧
    (block 7 6 4).length = 14 ∧
    (fixedBlock 4 6 4).length = 0 ∧
    (fixedBlock 5 6 4).length = 0 ∧
    (fixedBlock 6 6 4).length = 0 ∧
    (fixedBlock 7 6 4).length = 0 ∧
    closure 6 4 = true := by decide +kernel

private theorem b65 :
    (block 4 6 5).length = 0 ∧
    (block 5 6 5).length = 0 ∧
    (block 6 6 5).length = 12 ∧
    (block 7 6 5).length = 14 ∧
    (fixedBlock 4 6 5).length = 0 ∧
    (fixedBlock 5 6 5).length = 0 ∧
    (fixedBlock 6 6 5).length = 0 ∧
    (fixedBlock 7 6 5).length = 0 ∧
    closure 6 5 = true := by decide +kernel

private theorem b66 :
    (block 4 6 6).length = 0 ∧
    (block 5 6 6).length = 0 ∧
    (block 6 6 6).length = 7 ∧
    (block 7 6 6).length = 12 ∧
    (fixedBlock 4 6 6).length = 0 ∧
    (fixedBlock 5 6 6).length = 0 ∧
    (fixedBlock 6 6 6).length = 0 ∧
    (fixedBlock 7 6 6).length = 0 ∧
    closure 6 6 = true := by decide +kernel

private theorem b67 :
    (block 4 6 7).length = 0 ∧
    (block 5 6 7).length = 0 ∧
    (block 6 6 7).length = 0 ∧
    (block 7 6 7).length = 0 ∧
    (fixedBlock 4 6 7).length = 0 ∧
    (fixedBlock 5 6 7).length = 0 ∧
    (fixedBlock 6 6 7).length = 0 ∧
    (fixedBlock 7 6 7).length = 0 ∧
    closure 6 7 = true := by decide +kernel

private theorem b70 :
    (block 4 7 0).length = 0 ∧
    (block 5 7 0).length = 0 ∧
    (block 6 7 0).length = 0 ∧
    (block 7 7 0).length = 18 ∧
    (fixedBlock 4 7 0).length = 0 ∧
    (fixedBlock 5 7 0).length = 0 ∧
    (fixedBlock 6 7 0).length = 0 ∧
    (fixedBlock 7 7 0).length = 1 ∧
    closure 7 0 = true := by decide +kernel

private theorem b71 :
    (block 4 7 1).length = 0 ∧
    (block 5 7 1).length = 0 ∧
    (block 6 7 1).length = 0 ∧
    (block 7 7 1).length = 22 ∧
    (fixedBlock 4 7 1).length = 0 ∧
    (fixedBlock 5 7 1).length = 0 ∧
    (fixedBlock 6 7 1).length = 0 ∧
    (fixedBlock 7 7 1).length = 1 ∧
    closure 7 1 = true := by decide +kernel

private theorem b72 :
    (block 4 7 2).length = 0 ∧
    (block 5 7 2).length = 0 ∧
    (block 6 7 2).length = 0 ∧
    (block 7 7 2).length = 24 ∧
    (fixedBlock 4 7 2).length = 0 ∧
    (fixedBlock 5 7 2).length = 0 ∧
    (fixedBlock 6 7 2).length = 0 ∧
    (fixedBlock 7 7 2).length = 1 ∧
    closure 7 2 = true := by decide +kernel

private theorem b73 :
    (block 4 7 3).length = 0 ∧
    (block 5 7 3).length = 0 ∧
    (block 6 7 3).length = 0 ∧
    (block 7 7 3).length = 24 ∧
    (fixedBlock 4 7 3).length = 0 ∧
    (fixedBlock 5 7 3).length = 0 ∧
    (fixedBlock 6 7 3).length = 0 ∧
    (fixedBlock 7 7 3).length = 0 ∧
    closure 7 3 = true := by decide +kernel

private theorem b74 :
    (block 4 7 4).length = 0 ∧
    (block 5 7 4).length = 0 ∧
    (block 6 7 4).length = 0 ∧
    (block 7 7 4).length = 22 ∧
    (fixedBlock 4 7 4).length = 0 ∧
    (fixedBlock 5 7 4).length = 0 ∧
    (fixedBlock 6 7 4).length = 0 ∧
    (fixedBlock 7 7 4).length = 0 ∧
    closure 7 4 = true := by decide +kernel

private theorem b75 :
    (block 4 7 5).length = 0 ∧
    (block 5 7 5).length = 0 ∧
    (block 6 7 5).length = 0 ∧
    (block 7 7 5).length = 18 ∧
    (fixedBlock 4 7 5).length = 0 ∧
    (fixedBlock 5 7 5).length = 0 ∧
    (fixedBlock 6 7 5).length = 0 ∧
    (fixedBlock 7 7 5).length = 0 ∧
    closure 7 5 = true := by decide +kernel

private theorem b76 :
    (block 4 7 6).length = 0 ∧
    (block 5 7 6).length = 0 ∧
    (block 6 7 6).length = 0 ∧
    (block 7 7 6).length = 0 ∧
    (fixedBlock 4 7 6).length = 0 ∧
    (fixedBlock 5 7 6).length = 0 ∧
    (fixedBlock 6 7 6).length = 0 ∧
    (fixedBlock 7 7 6).length = 0 ∧
    closure 7 6 = true := by decide +kernel

private theorem b77 :
    (block 4 7 7).length = 0 ∧
    (block 5 7 7).length = 0 ∧
    (block 6 7 7).length = 0 ∧
    (block 7 7 7).length = 0 ∧
    (fixedBlock 4 7 7).length = 0 ∧
    (fixedBlock 5 7 7).length = 0 ∧
    (fixedBlock 6 7 7).length = 0 ∧
    (fixedBlock 7 7 7).length = 0 ∧
    closure 7 7 = true := by decide +kernel

private theorem blockChecks : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8, closure a b = true := by
  have h : (List.range 8).all (fun a => (List.range 8).all (fun b => closure a b)) = true := by
    simp only [eight, List.all_cons, List.all_nil, Bool.true_and, b00, b01, b02, b03, b04, b05, b06, b07, b10, b11, b12, b13, b14, b15, b16, b17, b20, b21, b22, b23, b24, b25, b26, b27, b30, b31, b32, b33, b34, b35, b36, b37, b40, b41, b42, b43, b44, b45, b46, b47, b50, b51, b52, b53, b54, b55, b56, b57, b60, b61, b62, b63, b64, b65, b66, b67, b70, b71, b72, b73, b74, b75, b76, b77]
  intro a ha b hb
  exact List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

theorem profileCounts :
    [(profiles 4).length, (profiles 5).length, (profiles 6).length, (profiles 7).length] =
      [1,54,351,810] := by
  simp only [profiles,eight,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    b00, b01, b02, b03, b04, b05, b06, b07, b10, b11, b12, b13, b14, b15, b16, b17, b20, b21, b22, b23, b24, b25, b26, b27, b30, b31, b32, b33, b34, b35, b36, b37, b40, b41, b42, b43, b44, b45, b46, b47, b50, b51, b52, b53, b54, b55, b56, b57, b60, b61, b62, b63, b64, b65, b66, b67, b70, b71, b72, b73, b74, b75, b76, b77]

theorem representativeCounts :
    [(fixedProfiles 4).length, (fixedProfiles 5).length, (fixedProfiles 6).length,
     (fixedProfiles 7).length] = [1,15,64,108] := by
  simp only [fixedProfiles,eight,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    b00, b01, b02, b03, b04, b05, b06, b07, b10, b11, b12, b13, b14, b15, b16, b17, b20, b21, b22, b23, b24, b25, b26, b27, b30, b31, b32, b33, b34, b35, b36, b37, b40, b41, b42, b43, b44, b45, b46, b47, b50, b51, b52, b53, b54, b55, b56, b57, b60, b61, b62, b63, b64, b65, b66, b67, b70, b71, b72, b73, b74, b75, b76, b77]

theorem fixed_of_mem {q : Corners} {k : Nat} (hlo : 4 ≤ k) (hhi : k ≤ 7)
    (hq : q ∈ representatives k) : q ∈ fixedProfiles k := by
  obtain ⟨p,hp,rfl⟩ := mem_representatives.mp hq
  simp only [profiles, block, List.mem_flatMap, List.mem_filter] at hp
  obtain ⟨a,ha,b,hb,hp,hf⟩ := hp
  have h := List.all_eq_true.mp (blockChecks a ha b hb) p hp
  have hpk : matrixPeak p.matrix = k := by
    have t := of_decide_eq_true hf
    exact t.2.2.2.2.2
  simp only [hpk, hlo, hhi, hf, and_self, if_true, decide_eq_true_eq] at h
  obtain ⟨ra,rb,rc,rd,allowedR,fixedR⟩ := h
  let r := representative p
  simp only [fixedProfiles, fixedBlock, block, cornerBlock, List.mem_flatMap, List.mem_filter,
    List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨r.a, ra, r.b, rb, ⟨⟨r.c,rc,r.d,rd,rfl⟩,allowedR⟩,fixedR⟩

end EditCode.ProfileCensus
