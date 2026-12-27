import MenuBills

/-! A lossless encoding of small histograms. Each frequency is
strictly below 1024. Equality of the encoded integers implies
equality against every test function used in the transfer. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
variable {L M : List Bill} {x y : Bill} {k : ℕ}

theorem rank_inj : Function.Injective ranked := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩,n⟩ ⟨⟨u,v⟩,⟨s,t⟩,m⟩ h
  have q {x y : Bool} (z : x.toNat=y.toNat) : x=y := by
    cases x <;> cases y <;> first | rfl | contradiction
  have := a.toNat_le
  have := b.toNat_le
  have := c.toNat_le
  have := d.toNat_le
  have := u.toNat_le
  have := v.toNat_le
  have := s.toNat_le
  have := t.toNat_le
  simp only [ranked] at h
  have e : n=m := by omega
  have w : a=u := q (by omega)
  have r : b=v := q (by omega)
  have i : c=s := q (by omega)
  have j : d=t := q (by omega)
  rw [w,r,i,j,e]

def billCode (L : List Bill) := (L.map fun v => 1024^ranked v).sum

private def upperSum (k : ℕ) (L : List Bill) :=
  (L.map fun v => if k ≤ ranked v then 1024^(ranked v-k) else 0).sum

private def levelCount (k : ℕ) (L : List Bill) :=
  (L.filter fun v => decide (ranked v=k)).length

private theorem level_digit (k : ℕ) (L : List Bill) :
    upperSum k L=levelCount k L+1024*upperSum (k+1) L := by
  induction L with
  | nil => simp [upperSum,levelCount]
  | cons v L ih =>
    unfold upperSum levelCount at *
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_iff]
    rcases lt_trichotomy (ranked v) k with a|a|a
    · rw [if_neg a.not_ge,if_neg a.ne,if_neg (show ¬k+1≤ranked v by omega)]
      omega
    · rw [if_pos a.ge,if_pos a,if_neg (show ¬k+1≤ranked v by omega),
        Nat.sub_eq_zero_of_le a.le,pow_zero,List.length_cons]
      omega
    rw [if_pos a.le,if_neg a.ne',if_pos (show k+1 ≤ ranked v from a),show ranked v-k=ranked v-(k+1)+1 by omega,pow_succ]
    omega

private theorem read_digit (b : L.length<1024) (j : ℕ) :
    upperSum j L=billCode L/1024^j := by
  induction j with
  | zero => simp [upperSum,billCode]
  | succ j h =>
    have a : levelCount j L < 1024 := lt_of_le_of_lt (List.length_filter_le _ L) b
    rw [pow_succ,← Nat.div_div_eq_div_mul,← h,level_digit j L,Nat.add_mul_div_left _ _
      (by decide),Nat.div_eq_of_lt a,zero_add]

theorem bill_digit (b : L.length<1024) (v : Bill) :
    L.count v=billCode L/1024^ranked v%1024 := by
  have r : L.count v=levelCount (ranked v) L := by
    rw [List.count_eq_length_filter,levelCount]
    have z : (fun x : Bill => x==v)=(fun x => decide (ranked x=ranked v)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [rank_inj.eq_iff]
    rw [z]
  rw [← read_digit b,level_digit,Nat.add_mul_mod_self_left,← r,
    Nat.mod_eq_of_lt (lt_of_le_of_lt List.count_le_length b)]

theorem code_exact (b : L.length<1024) (d : M.length<1024) (e : billCode L=billCode M) :
    L.Perm M := List.perm_iff_count.mpr fun v => by rw [bill_digit b,bill_digit d,e]

theorem code_order (L : List Bill) : billCode (orderedBills L)=billCode L := bill_sum ..

theorem length_order (L : List Bill) : (orderedBills L).length=L.length := by
  simpa using bill_sum L (fun _ => 1)

end Hex.Honey
