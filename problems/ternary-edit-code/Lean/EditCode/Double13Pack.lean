import Std

namespace EditCode.Double13

/-- Build a word of at most 64 bits before joining larger, equally-sized blocks. -/
private def smallBlock (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let low := smallBlock p start n
    if p (start+n) then low ||| (1 <<< n) else low

private theorem small_hit (p : Nat → Bool) (start n i : Nat) (lt : i < n)
    (h : p (start+i) = true) : (smallBlock p start n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i
      simp [smallBlock,h,Nat.shiftLeft_eq]
    · have hit := ih (by omega)
      cases b : p (start+n) <;> simp [smallBlock,b,hit]

/-- The low half and the shifted high half are combined just once at each level. -/
def pack (p : Nat → Bool) : Nat → Nat → Nat
  | 0, start => (p start).toNat
  | d+1, start =>
    if d < 6 then smallBlock p start (2^(d+1)) else
      let width := 2^d
      pack p d start ||| (pack p d (start+width) <<< width)

theorem pack_hit (p : Nat → Bool) (depth start : Nat) {i : Nat} (lt : i < 2^depth)
    (h : p (start+i) = true) : (pack p depth start).testBit i = true := by
  induction depth generalizing start i with
  | zero =>
    have eq : i = 0 := by simpa using lt
    subst i
    simp only [Nat.add_zero] at h
    simp [pack,h]
  | succ d ih =>
    rw [pack]
    split
    · exact small_hit p start _ i lt h
    · by_cases small : i < 2^d
      · simp [Nat.testBit_or,ih start small h]
      · have upper : i - 2^d < 2^d := by rw [Nat.pow_succ] at lt; omega
        have shift : start+2^d+(i-2^d) = start+i := by omega
        have hit := ih (start+2^d) upper (shift ▸ h)
        simp [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.le_of_not_gt small,hit]

end EditCode.Double13
