import EditCode.Double13Bridge
import EditCode.Double13Pack

namespace EditCode.Double13

def permission (right : Array Nat) (depth : Nat) (x : Tail) : Nat :=
  let forbidden := bad x
  let n := right.size
  pack (fun j => if h : j < n then right[j] &&& forbidden == 0 else false) depth 0

def tables (right : Array Nat) (depth : Nat) : Vector Nat 243 :=
  Vector.ofFn (permission right depth)

def check (left right : Array Nat) (depth third : Nat) : Bool :=
  if right.size > 2^depth then false else
  let t := tables right depth
  let ids := 2^right.size-1
  left.all fun m => rejectsCore (fun x => t[x.val]) ids right third m

theorem check_sound {left right : Array Nat} {k0 k1 depth third : Nat}
    (lcover : Covers k0 left) (rcover : Covers k1 right)
    (verified : check left right depth third = true)
    {c : List Word} (hc : ValidCode c)
    (sz0 : symbolCount c firstSymbol 0 = k0)
    (sz1 : symbolCount c firstSymbol 1 = k1)
    (sz2 : third ≤ symbolCount c firstSymbol 2) : False := by
  unfold check at verified
  split at verified
  · contradiction
  · rename_i fits
    apply rows_impossible lcover rcover (fun x => (tables right depth)[x.val]) (2^right.size-1)
      _ _ _ hc sz0 sz1 sz2
    · intro i
      simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using i.isLt
    · intro i x good
      simp only [tables,Vector.getElem_ofFn,permission]
      apply pack_hit _ depth 0 (by have := i.isLt; omega)
      simp only [Nat.zero_add,dif_pos i.isLt,good,beq_self_eq_true]
    · intro j
      exact (Array.all_eq_true_iff_forall_mem.mp verified) _ (Array.getElem_mem j.isLt)

end EditCode.Double13
