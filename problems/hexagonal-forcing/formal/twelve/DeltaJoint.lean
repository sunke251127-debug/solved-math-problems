import DeltaTriad

/-! Recover two unordered triples with fixed sum from their six entries. The argument respects multiplicities. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
theorem short_equal (n : X.card=Y.card) (s : X.card≤1) (e : X.sum=Y.sum) : X=Y := by
  by_cases b : X.card=0
  · rw [Multiset.card_eq_zero.mp b,Multiset.card_eq_zero.mp (n.symm.trans b)]
  have j : X.card=1 := by omega
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp j
  obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp (n.symm.trans j)
  simp at e
  rw [e]

theorem overlap (p : Triple h X) (q : Triple h Y)
    (b : U ≤ X) (c : U ≤ Y) (l : 2≤U.card) : X=Y := by
  obtain ⟨Z,g⟩ := Multiset.le_iff_exists_add.mp b
  obtain ⟨W,d⟩ := Multiset.le_iff_exists_add.mp c
  have i := p.size.trans q.size.symm
  have j := p.total.trans q.total.symm
  have m := p.size
  rw [g,Multiset.card_add] at m
  rw [g,d,Multiset.card_add,Multiset.card_add] at i
  rw [g,d,Multiset.sum_add,Multiset.sum_add] at j
  rw [g,d,short_equal (X:=Z) (Y:=W) (by omega) (by omega) (by omega)]

theorem ordered (p : Triple h X)
    (r : Triple h U) (s : Triple h V) (e : X+Y=U+V) :
    (X=U ∧ Y=V) ∨ (X=V ∧ Y=U) := by
  have a : X-U≤V := Multiset.sub_le_iff_le_add'.mpr (e ▸ Multiset.le_add_right X Y)
  have b := Multiset.sub_add_inter X U
  have c := congrArg Multiset.card b
  rw [Multiset.card_add,p.size] at c
  by_cases z : 2≤(X ∩ U).card
  · have k := overlap p r Multiset.inter_le_left Multiset.inter_le_right z
    rw [k] at e
    exact Or.inl ⟨k,add_left_cancel e⟩
  have k := overlap p s (Multiset.sub_le_self _ _) a (by omega)
  rw [k,add_comm U V] at e
  exact Or.inr ⟨k,add_left_cancel e⟩

end Shores.Delta
end Hex.Honey
