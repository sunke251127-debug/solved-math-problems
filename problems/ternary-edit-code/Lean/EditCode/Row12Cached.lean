import EditCode.Row12Ranges

namespace EditCode.Row12
namespace Cached

-- Unfolding `allowed` gives the union of marks of the missing midpoints.
private def missing (cat : CatalogueData.Catalog) (pool : Nat) : List Mid → Nat
  | [] => 0
  | v::vs =>
    if pool.testBit v.val then missing cat pool vs
    else cat.marks[v.val] ||| missing cat pool vs

private theorem missing_inter (cat : CatalogueData.Catalog) (a b : Nat) (vs : List Mid) :
    missing cat (a &&& b) vs = missing cat a vs ||| missing cat b vs := by
  induction vs with
  | nil => simp [missing]
  | cons v vs ih =>
    cases ha : a.testBit v.val <;> cases hb : b.testBit v.val <;>
      simp only [missing,Nat.testBit_and,ha,hb,ih,Bool.false_and,Bool.true_and,
        Bool.false_eq_true,if_false,if_true] <;>
      apply Nat.eq_of_testBit_eq <;> intro i <;> simp only [Nat.testBit_or] <;>
      cases (missing cat a vs).testBit i <;> cases (missing cat b vs).testBit i <;>
        cases (cat.marks[v.val]).testBit i <;> rfl

private theorem allowed_inter (cat : CatalogueData.Catalog) (a b : Nat) :
    allowed cat (a &&& b) = allowed cat a &&& allowed cat b := by
  let yes := 2^cat.entries.size-1
  let vs := List.finRange 81
  change (yes ^^^ (yes &&& missing cat (a &&& b) vs)) =
    (yes ^^^ (yes &&& missing cat a vs)) &&& (yes ^^^ (yes &&& missing cat b vs))
  rw [missing_inter]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases yes.testBit i <;> cases (missing cat a vs).testBit i <;>
    cases (missing cat b vs).testBit i <;> rfl

private def inter (a b : PoolSet) : PoolSet := Vector.ofFn fun s =>
  Vector.ofFn fun k => a[s.val][k.val] &&& b[s.val][k.val]

private theorem views_inter (a b : Nat) : inter (views a) (views b) = views (a &&& b) := by
  apply Vector.ext; intro s hs
  apply Vector.ext; intro k hk
  simp only [inter,views,Vector.getElem_ofFn]
  rw [←allowed_inter]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  simp [localPool,Nat.testBit_shiftRight,Nat.testBit_and]

private def singles := Vector.ofFn fun v : Double13.Tail => views (Double13.neighbors 0 v)
private def full := views BitSearch.whole

private def collect : Nat → Nat → PoolSet → PoolSet
  | 0, _, acc => acc
  | n+1, bits, acc =>
    if bits=0 then acc else
      let i := CatalogueSearch.lowest bits
      if h : i<243 then collect n (BitCapacity.dropLow bits) (inter acc singles[i]) else acc

private theorem collect_eq (n bits pool : Nat) : collect n bits (views pool) =
    views (Double13.meet (Double13.neighbors 0) n bits pool) := by
  induction n generalizing bits pool with
  | zero => rfl
  | succ n ih =>
    unfold collect Double13.meet
    split
    · rfl
    · dsimp only
      split
      · simpa only [singles,Vector.getElem_ofFn,views_inter] using
          ih (BitCapacity.dropLow bits) (pool &&& Double13.neighbors 0 ⟨_,by assumption⟩)
      · rfl

def test (core : Nat) : Bool :=
  let pre := collect 13 core full
  let allowed := Double13.meet (Double13.neighbors 0) 13 core BitSearch.whole
  let low := allowed &&& ResidualRows.rowMask 2
  plans.any fun p =>
    let q := quota p
    solve q 3 (List.finRange 3) (Vector.ofFn fun s => pre[s.val][(q s).val]) low

theorem test_eq (core : Nat) : test core = Row12.test core := by
  simp only [test,full,collect_eq,Row12.test]

end Cached

def fastCheckRange (entries : Array Nat) (lo hi : Nat) := entries.all (fun m => !Cached.test m) lo hi

theorem blocked_of_fastCheck {entries : Array Nat} {lo hi : Nat}
    (h : fastCheckRange entries lo hi = true) : Blocked entries lo hi := by
  apply blocked_of_check
  simpa only [fastCheckRange,Cached.test_eq,checkRange] using h

end EditCode.Row12
