import WidthBooks
import ZoneLists

/-! An affine relation between the number and the total size of the areas. In particular the number is determined by the area of the nonterminal part. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}

theorem room_budget (a : Optimal D.A 10) : D.rest.card+2*Fintype.card D.Area=46 := by
  obtain ⟨w,t,e⟩ := exact_sizes D a
  have b : ∀ x ∈ shapeRows, x.sum+2*x.length=46 := by decide +kernel
  have c : w.length=Fintype.card D.Area := by rw [← card_sizes D,← e,Multiset.coe_card]
  have d : D.rest.card=∑ i : D.Area, i.val.card :=
    (congrArg Finset.card (regions_all D.rest)).symm.trans ((regions D.rest).card univ)
  have v := added D e id
  simp only [List.map_id,id_eq] at v
  rw [d,← v,← c]
  exact b w t

theorem room_bounds (a : Optimal D.A 10) {X : Finset Pt}
    (t : X ⊆ D.terminals.all) (h : X.card=38+2*n) (g : 46≤D.rest.card+2*n) :
    D.rest.card+2*n=46 ∧ Fintype.card D.Area=n := by
  have u : D.rest.card+X.card≤D.A.card := by
    rw [← card_union_of_disjoint (D.room_sep.mono_right t)]
    exact card_le_card (union_subset D.rest_sub (t.trans D.all_sub))
  have y : D.A.card=84 := by rw [a.2.2.2,formula];decide
  have e := room_budget a
  omega

end Hex.Honey.Books
