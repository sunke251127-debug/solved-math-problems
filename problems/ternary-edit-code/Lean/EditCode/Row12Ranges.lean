import EditCode.Row12Search

namespace EditCode.Row12

def checkRange (entries : Array Nat) (lo hi : Nat) : Bool :=
  entries.all (fun m => !test m) lo hi

def Blocked (entries : Array Nat) (lo hi : Nat) : Prop :=
  ∀ i : Fin entries.size, lo ≤ i.val → i.val < hi → test entries[i.val] = false

theorem blocked_of_check {entries : Array Nat} {lo hi : Nat}
    (h : checkRange entries lo hi = true) : Blocked entries lo hi := by
  intro i left right
  have v := Array.all_iff_forall.mp h i.val i.isLt ⟨left,right⟩
  simpa only [Bool.not_eq_true'] using v

theorem join {entries : Array Nat} {a b c : Nat} (ab : Blocked entries a b)
    (bc : Blocked entries b c) : Blocked entries a c := by
  intro i lo hi
  by_cases less : i.val < b
  · exact ab i lo less
  · exact bc i (by omega) hi

theorem finishRanges {entries : Array Nat} {hi : Nat} (h : Blocked entries 0 hi)
    (cap : entries.size ≤ hi) : ∀ i : Fin entries.size, test entries[i.val] = false :=
  fun i => h i (Nat.zero_le _) (Nat.lt_of_lt_of_le i.isLt cap)

end EditCode.Row12
