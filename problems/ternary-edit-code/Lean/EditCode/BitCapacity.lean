import EditCode.Search

namespace EditCode.BitCapacity

/-- Clearing the lowest set bit only needs one decrement and one intersection. -/
def dropLow (n : Nat) := n &&& (n-1)

private theorem higher_preserved {n i j : Nat} (lt : i < j)
    (hi : n.testBit i = true) (hj : n.testBit j = true) :
    (dropLow n).testBit j = true := by
  have small : (n % 2^j).testBit i = true := by simp [Nat.testBit_mod_two_pow,lt,hi]
  have hn : n % 2^j ≠ 0 := by intro h; simp [h] at small
  have bound := Nat.mod_lt n (Nat.two_pow_pos j)
  have eqn := Nat.mod_add_div n (2^j)
  have eq : n-1 = (n%2^j-1) + 2^j*(n/2^j) := by omega
  have divEq : (n-1)/2^j = n/2^j := by
    rw [eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
      Nat.div_eq_of_lt (show n%2^j-1 < 2^j by omega),Nat.zero_add]
  rw [dropLow,Nat.testBit_and,hj,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,divEq]
  exact Nat.testBit_eq_decide_div_mod_eq.symm.trans hj

theorem only_one {n i j : Nat} (hi : n.testBit i = true) (hj : n.testBit j = true)
    (di : (dropLow n).testBit i = false) (dj : (dropLow n).testBit j = false) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have b := higher_preserved h hi hj
    simp [dj] at b
  · exact h
  · have b := higher_preserved h hj hi
    simp [di] at b

def enough : Nat → Nat → Bool
  | 0, _ => true
  | k+1, n => n != 0 && enough k (dropLow n)

theorem complete {N k n : Nat} {c : List (Fin N)} (hc : c.Nodup)
    (hin : ∀ w ∈ c, n.testBit w.val = true) (hk : k ≤ c.length) :
    enough k n = true := by
  induction k generalizing c n with
  | zero => rfl
  | succ k ih =>
    have hn : n ≠ 0 := by
      rintro rfl
      cases c with
      | nil => simp at hk
      | cons y ys => have := hin y List.mem_cons_self; simp at this
    simp only [enough,bne_iff_ne.mpr hn,Bool.true_and]
    by_cases hole : ∃ w ∈ c, (dropLow n).testBit w.val = false
    · obtain ⟨v,hv,hd⟩ := hole
      obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := fun a b : Fin N => a ≠ b)
        (@Ne.symm _) hc hv
      apply ih hr _ (by omega)
      intro w hw
      have hw' := hm w hw
      cases eq : (dropLow n).testBit w.val with
      | true => rfl
      | false =>
        exact False.elim (hw'.2 (Fin.ext (only_one (hin v hv) (hin w hw'.1) hd eq)))
    · apply ih hc _ (by omega)
      intro w hw
      cases eq : (dropLow n).testBit w.val with
      | true => rfl
      | false => exact False.elim (hole ⟨w,hw,eq⟩)

end EditCode.BitCapacity
