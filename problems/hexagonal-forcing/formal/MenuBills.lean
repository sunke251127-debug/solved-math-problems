import FlagRows
import JointTree

/-! Permuting the full list by the rate-relevant data leaves all
sums against arbitrary test functions unchanged. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

theorem Menu.bills (a : Menu R n L P) (K : D.Key i R.rel c)
    (x : t ∈ D.joint i) (z : u ∈ D.joint i) :
    D.Bills i t u (billsOf L (K.flag t) (K.flag u)) := by
  let W := fun v : Tag => K.row (value m v.a)
  have all : D.rows i=L.toFinset.image W := by
    ext s
    constructor
    · intro h
      obtain ⟨f,y,rfl⟩ := K.row_full h
      obtain ⟨v,p,rfl⟩ := a.rows.find y
      exact mem_image.mpr ⟨v,p,rfl⟩
    intro h
    obtain ⟨v,b,rfl⟩ := mem_image.mp h
    exact K.row_ok (Tag.order (a.rows.ok v (List.mem_toFinset.mp b)))
  have inj : Set.InjOn W ↑L.toFinset := fun _ b _ d h =>
    a.rows.separate b d (K.row_inj h)
  have uniq : L.Nodup := List.Nodup.of_map _ a.rows.diff
  intro F
  rw [all,sum_image inj,billsOf,bill_sum,List.map_map,← List.sum_toFinset _ uniq]
  exact sum_congr rfl fun v b => congrArg F (same_bill K x z
    (a.rows.ok v (List.mem_toFinset.mp b)) a.legal)

def regularBills (L : List Tag) (P : List (Fin m × Bool)) (one two : List Bill) :=
  ∀ p ∈ P, ∀ q ∈ P, p=q ∨ p.2 ≠ q.2 →
    billsOf L p q=if p=q then one else two

theorem Menu.use_bills (a : Menu R n L P) (K : D.Key i R.rel c)
    {A B : List Bill} (q : regularBills L P A B)
    (x : t ∈ D.joint i) (z : u ∈ D.joint i) (p : K.flag t ∈ P) (v : K.flag u ∈ P)
    (d : D.DistinctHues i) : D.Bills i t u (if t=u then A else B) := by
  have e : K.flag t=K.flag u ↔ t=u :=
    ⟨fun y => K.flag_inj x z (congrArg Prod.fst y),congrArg _⟩
  have c : K.flag t=K.flag u ∨ (K.flag t).2 ≠ (K.flag u).2 :=
    or_iff_not_imp_left.mpr (fun h w => h (e.mpr (d _ x _ z (K.same_tint.mp w))))
  have b := a.bills K x z
  rw [q _ p _ v c] at b
  simpa only [e] using b

end Hex.Honey.Charge
