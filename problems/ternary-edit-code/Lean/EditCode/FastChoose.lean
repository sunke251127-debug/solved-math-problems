import EditCode.BitSearch
import EditCode.BitCapacity
import EditCode.PackedAdjNative

namespace EditCode.FastChoose

open BitSearch (Has Contains in_inter)
open BitCapacity (dropLow)

def changed (n : Nat) := n ^^^ dropLow n
def pivot (n : Nat) : Word := Fin.ofNat 729 (changed n).log2

private theorem changed_spec (n i : Nat) : (changed n).testBit i = true ↔
    n.testBit i = true ∧ (dropLow n).testBit i = false := by
  simp only [changed,dropLow,Nat.testBit_xor,Nat.testBit_and]
  cases n.testBit i <;> cases (n-1).testBit i <;> decide

theorem preserved {n : Nat} {w : Word} (h : Has n w) (hne : w ≠ pivot n) :
    Has (dropLow n) w := by
  cases hd : (dropLow n).testBit w.val with
  | true => exact hd
  | false =>
    have hit := (changed_spec n w.val).mpr ⟨h,hd⟩
    have nonzero : changed n ≠ 0 := by intro e; simp [e] at hit
    have hi := (changed_spec n _).mp (Nat.testBit_log2 nonzero)
    have same := BitCapacity.only_one h hi.1 hd hi.2
    apply False.elim (hne ?_)
    apply Fin.ext
    simp [pivot,Fin.ofNat,← same,Nat.mod_eq_of_lt w.isLt]

/-- Enumerate a cell's choices by clearing its lowest live bit in each branch. -/
def choose (finish : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | _, 0, _, common => finish common
  | 0, _+1, _, _ => true
  | f+1, k+1, pool, common =>
    if !BitCapacity.enough (k+1) pool then false else
      let near := PackedAdj.adj (pivot pool)
      let rest := dropLow pool
      choose finish f k (rest &&& near) (common &&& near) ||
        choose finish f (k+1) rest common

theorem complete (finish : Nat → Bool) {f k pool common : Nat} {A B : List Word}
    (ha : ValidCode A) (hpool : Contains pool A) (hk : k ≤ A.length)
    (cross : ∀ x ∈ A, ∀ y ∈ B, Compatible x y) (hcommon : Contains common B)
    (done : ∀ us, Contains us B → finish us = true) :
    choose finish f k pool common = true := by
  induction f generalizing A k pool common with
  | zero => cases k with
            | zero => exact done _ hcommon
            | succ k => rfl
  | succ f ih =>
    cases k with
    | zero => exact done _ hcommon
    | succ k =>
      have he := BitCapacity.complete ha.nodup hpool hk
      simp only [choose,he,Bool.not_true,Bool.false_eq_true,if_false,Bool.or_eq_true]
      by_cases h : pivot pool ∈ A
      · left
        obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := Compatible) (fun h => h.symm) ha h
        apply ih hr _ (by omega) (fun x hx => cross x (hm x hx).1)
          (fun y hy => in_inter (hcommon y hy) (PackedAdj.Native.sound (cross _ h y hy)))
        intro y hy
        have hy' := hm y hy
        have hne : y ≠ pivot pool := by
          intro e
          have hh : Compatible y y := e ▸ hy'.2
          simp [Compatible,distance] at hh
        exact in_inter (preserved (hpool y hy'.1) hne) (PackedAdj.Native.sound hy'.2)
      · right
        exact ih ha (fun y hy => preserved (hpool y hy) (fun e => h (e ▸ hy))) hk cross hcommon

end EditCode.FastChoose
