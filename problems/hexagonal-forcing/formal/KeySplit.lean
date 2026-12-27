import KeyChunks

/-! A bit partition checks separation by reducing to short lists.
The particular partitioning function need not be injective. -/
namespace Hex.Honey.Grow

def digit (n : ℕ) (x : ℤ) : Bool := (x.toNat % 2147483647).testBit n

def sparse : ℕ → List ℤ → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _::_::_ => false
  | n+1, x::y::s =>
    let v := x::y::s
    sparse n (v.filter (digit n)) && sparse n (v.filter fun j => !digit n j)

theorem nodup_sides {α : Type} {v : List α} {p : α → Bool}
    (l : (v.filter p).Nodup) (r : (v.filter fun x => !p x).Nodup) : v.Nodup := by
  apply (List.filter_append_perm p v).nodup_iff.mp
  refine List.nodup_append.mpr ⟨l,r,?_⟩
  rintro x m _ n rfl
  have := (List.mem_filter.mp n).2
  simp [(List.mem_filter.mp m).2] at this

theorem sparse_keys (d : ℕ) {v : List ℤ} (b : sparse d v=true) : v.Nodup := by
  induction d generalizing v with
  | zero =>
    match v with
    | [] => simp
    | [_] => simp
    | _::_::_ => contradiction
  | succ d ih =>
    match v with
    | [] => simp
    | [_] => simp
    | x::y::l =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp b
      exact nodup_sides (p:=digit d) (ih p) (ih q)

end Hex.Honey.Grow
