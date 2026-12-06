import EditCode.CatalogueSearch
import EditCode.ResidualRows
import EditCode.FiveBridge
import EditCode.PackedAdjNative
import EditCode.Double13Envelope

namespace EditCode.Double13

abbrev Tail := Five.Vertex

def word (i : Digit) (v : Tail) : Word :=
  ⟨243*i.val+v.val,by have := i.isLt; have := v.isLt; omega⟩

theorem word_of_tail {w : Word} {i : Digit} (h : firstSymbol w=i) : word i (tailIndex w) = w := by
  apply Fin.ext
  have e := congrArg Fin.val h
  change w.val/243 = i.val at e
  change 243*i.val + w.val%243 = w.val
  omega

/-- The depth bound can leave extra candidates alive on malformed inputs. -/
def meet (table : Tail → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k+1, bits, acc =>
    if bits=0 then acc else
      let i := CatalogueSearch.lowest bits
      if h : i<243 then meet table k (BitCapacity.dropLow bits) (acc &&& table ⟨i,h⟩) else acc

private theorem lowest_hit {n : Nat} (nz : n ≠ 0) : n.testBit (CatalogueSearch.lowest n) = true := by
  have small : BitCapacity.dropLow n < n := by
    have le : n &&& (n-1) ≤ n-1 := Nat.and_le_right
    unfold BitCapacity.dropLow
    omega
  have changed : n ^^^ BitCapacity.dropLow n ≠ 0 := by
    intro e
    have same : n = BitCapacity.dropLow n := by
      apply Nat.eq_of_testBit_eq
      intro j
      have hj := congrArg (fun z : Nat => z.testBit j) e
      change (n ^^^ BitCapacity.dropLow n).testBit j = (0 : Nat).testBit j at hj
      rw [Nat.zero_testBit] at hj
      rw [Nat.testBit_xor] at hj
      cases v : n.testBit j <;> cases q : (BitCapacity.dropLow n).testBit j <;> simp_all
    omega
  have hit := Nat.testBit_log2 changed
  change (n ^^^ BitCapacity.dropLow n).testBit (CatalogueSearch.lowest n) = true at hit
  simp only [BitCapacity.dropLow,Nat.testBit_xor,Nat.testBit_and] at hit
  cases x : n.testBit (CatalogueSearch.lowest n) <;> simp_all

theorem meet_hit (table : Tail → Nat) (fuel : Nat) {bits acc j : Nat}
    (initial : acc.testBit j = true)
    (keep : ∀ v : Tail, bits.testBit v.val = true → (table v).testBit j = true) :
    (meet table fuel bits acc).testBit j = true := by
  induction fuel generalizing bits acc with
  | zero => exact initial
  | succ k ih =>
    unfold meet
    split
    · exact initial
    · rename_i nz
      dsimp only
      split
      · rename_i h
        apply ih
        · simp [initial,keep ⟨_,h⟩ (lowest_hit nz)]
        · intro v hv
          exact keep v (Bool.and_eq_true_iff.mp (by simpa [BitCapacity.dropLow,Nat.testBit_and] using hv)).1
      · exact initial

def mask243 := 2^243-1

private theorem mask243_bit (i : Nat) : mask243.testBit i = decide (i < 243) := Nat.testBit_two_pow_sub_one 243 i

def bad (x : Tail) : Nat :=
  mask243 ^^^ ((PackedAdj.adj (word 0 x) >>> 243) &&& mask243)

theorem no_bad {x : Tail} {right : Nat}
    (cross : ∀ y : Tail, right.testBit y.val = true → Compatible (word 0 x) (word 1 y)) :
    right &&& bad x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 243
  · by_cases used : right.testBit i = true
    · let y : Tail := ⟨i,hi⟩
      have hit := PackedAdj.Native.sound (cross y used)
      change (PackedAdj.adj (word 0 x)).testBit (243+i) = true at hit
      simp [bad,Nat.testBit_xor,Nat.testBit_and,mask243_bit,
        Nat.testBit_shiftRight,hi,hit]
    · simp [Nat.testBit_and,show right.testBit i = false from Bool.eq_false_iff.mpr used]
  · simp [bad,Nat.testBit_xor,Nat.testBit_and,mask243_bit,hi]

def neighbors (i : Digit) (v : Tail) := PackedAdj.adj (word i v)

private theorem low_clique {n p : Nat} {c : List Word} (hc : ValidCode c)
    (inside : BitSearch.Contains p c) (size : n ≤ c.length) :
    ColorPivots.choose PackedAdj.adj (fun _ => true) n p 0 = true := by
  apply ColorPivots.choose_complete PackedAdj.adj _ PackedAdj.Native.sound
    (A := c) (B := []) hc inside size
  · simp
  · simp [BitSearch.Contains]
  · simp

def rejectsCore (tables : Tail → Nat) (allIds : Nat) (right : Array Nat)
    (third leftBits : Nat) : Bool :=
  let ids := meet tables 13 leftBits allIds
  if ids=0 then true else
    let low := meet (neighbors 0) 13 leftBits (ResidualRows.rowMask 2)
    !CatalogueSearch.visit (fun j =>
      let r := right[j]?.getD 0
      ColorPivots.choose PackedAdj.adj (fun _ => true) third (meet (neighbors 1) 13 r low) 0) ids

theorem rejectsCore_sound {tables : Tail → Nat} {allIds : Nat} {right : Array Nat}
    {third leftBits : Nat} {id : Fin right.size} {low : List Word}
    (checked : rejectsCore tables allIds right third leftBits = true)
    (inUniverse : allIds.testBit id.val = true)
    (allowed : ∀ x : Tail, leftBits.testBit x.val = true → (tables x).testBit id.val = true)
    (valid : ValidCode low) (size : third ≤ low.length) (row : ∀ w ∈ low, firstSymbol w = 2)
    (leftCross : ∀ x : Tail, leftBits.testBit x.val = true → ∀ w ∈ low, Compatible (word 0 x) w)
    (rightCross : ∀ y : Tail, right[id.val].testBit y.val = true → ∀ w ∈ low, Compatible (word 1 y) w) :
    False := by
  have alive := meet_hit tables 13 inUniverse allowed
  have nz : meet tables 13 leftBits allIds ≠ 0 := by intro e; simp [e] at alive
  have inLow (w : Word) (hw : w ∈ low) :
      (meet (neighbors 0) 13 leftBits (ResidualRows.rowMask 2)).testBit w.val = true :=
    meet_hit _ _ (ResidualRows.has_row (row w hw)) (fun x hx => PackedAdj.Native.sound (leftCross x hx w hw))
  have final (w : Word) (hw : w ∈ low) :
      (meet (neighbors 1) 13 right[id.val]
        (meet (neighbors 0) 13 leftBits (ResidualRows.rowMask 2))).testBit w.val = true :=
    meet_hit _ _ (inLow w hw) (fun y hy => PackedAdj.Native.sound (rightCross y hy w hw))
  have yes := low_clique valid final size
  unfold rejectsCore at checked
  simp only [nz,if_false,Bool.not_eq_true'] at checked
  let f := fun (j : Nat) => ColorPivots.choose PackedAdj.adj (fun _ => true) third
    (meet (neighbors 1) 13 (right[j]?.getD 0) (meet (neighbors 0) 13 leftBits (ResidualRows.rowMask 2))) 0
  have existsId := CatalogueSearch.visit_complete f alive
    (by simpa only [f,Array.getElem?_eq_getElem id.isLt,Option.getD_some] using yes)
  exact Bool.noConfusion (checked.symm.trans existsId)

end EditCode.Double13
