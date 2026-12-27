import LocalMoves
import MenuStats

/-! Only three pieces of local data are needed: the two flags
and the total number of flippable coordinates. -/
namespace Hex.Honey
open Finset
open scoped Classical

abbrev Flag := Bool × Bool
abbrev Bill := Flag × Flag × ℕ
abbrev Rate := Flag → ℕ → ℕ

def ranked (a : Bill) : ℕ := 16*a.2.2 + 8*a.1.1.toNat + 4*a.1.2.toNat +
  2*a.2.1.1.toNat+a.2.1.2.toNat

def billInsert (a : Bill) : List Bill → List Bill
  | [] => [a]
  | b::B => if ranked a ≤ ranked b then a::b::B else b::billInsert a B

def orderedBills : List Bill → List Bill
  | [] => []
  | b::B => billInsert b (orderedBills B)

theorem insert_total (a : Bill) (F : Bill → ℕ) (B : List Bill) :
    ((billInsert a B).map F).sum=F a+(B.map F).sum := by
  induction B with
  | nil => simp [billInsert]
  | cons b B ih =>
    rw [billInsert]
    split
    · simp
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

theorem bill_sum (B : List Bill) (F : Bill → ℕ) :
    ((orderedBills B).map F).sum=(B.map F).sum :=
  by
    induction B with
    | nil => rfl
    | cons b B ih => rw [orderedBills,insert_total,ih,List.map_cons,List.sum_cons]

namespace World
variable (D : World) {i : D.Area} {t u : D.Gate}
variable {s : D.Block → Bool} {S : Finset D.Area}

noncomputable def flagAt (S : Finset D.Area) (t : D.Gate) (s : D.Block → Bool) : Flag :=
  (D.activeAt t s,decide (t.val ∈ D.movable S s))

noncomputable def gateBill (i : D.Area) (t u : D.Gate) (s : D.Block → Bool) : Bill :=
  (D.flagAt {i} t s,D.flagAt {i} u s,(D.movable {i} s).card)

def Bills (i : D.Area) (t u : D.Gate) (B : List Bill) :=
  ∀ F : Bill → ℕ, (∑ g ∈ D.rows i, F (D.gateBill i t u g))=(B.map F).sum

end World

namespace Charge
open Frontier
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

def readFlag (p : Fin m × Bool) (v : Tag) : Flag :=
  (fires p v,v.b.testBit p.1.val)

def readBill (p q : Fin m × Bool) (v : Tag) : Bill :=
  (readFlag p v,readFlag q v,pop v.b m)

def billsOf (L : List Tag) (p q : Fin m × Bool) := orderedBills (L.map (readBill p q))

theorem same_flag (K : D.Key i R.rel c) (x : t ∈ D.joint i) {v : Tag} (y : v.safe R)
    (l : R.legal) :
    D.flagAt {i} t (K.row (value m v.a))=readFlag (K.flag t) v := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [World.flagAt,World.when_active,K.row_lit x,readFlag,fires,beq_iff_eq]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [World.flagAt,decide_eq_true_iff,readFlag,
    K.move_pins (Tag.order y) ((D.near ..).mpr (D.at_joint.mp x).1),Tag.pins_eq y l]
  exact at_bit

theorem same_bill (K : D.Key i R.rel c) (x : t ∈ D.joint i) (z : u ∈ D.joint i)
    {v : Tag} (y : v.safe R) (l : R.legal) :
    D.gateBill i t u (K.row (value m v.a))=readBill (K.flag t) (K.flag u) v := by
  rw [World.gateBill,same_flag K x y l,same_flag K z y l,K.move_size (Tag.order y),
    Tag.pins_eq y l,pop_decode]
  rfl

end Charge
end Hex.Honey
