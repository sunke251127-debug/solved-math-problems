import WidthFilter

/-! Attach the checked list of sizes to the actual cell components of an optimal order-ten graph. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

open scoped Classical
variable (D : World) {w : List ℕ}

noncomputable def sizesOf :=
  (univ : Finset D.Area).val.map (fun i => i.val.card)

theorem card_sizes : (sizesOf D).card=Fintype.card D.Area := by
  rw [sizesOf,Multiset.card_map,← Finset.card_def,card_univ]

theorem added (e : (w : Multiset ℕ)=sizesOf D) (z : ℕ → ℕ) :
    (w.map z).sum=∑ i : D.Area, z i.val.card := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,e,sizesOf,Multiset.map_map]
  rfl

theorem to_layout (a : Optimal D.A 10) (e : (w : Multiset ℕ)=sizesOf D) :
    layout w := by
  have hk : 3≤10 := by decide
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have c : w.length=Fintype.card D.Area := by
    rw [← card_sizes D,← e,Multiset.coe_card]
  have y := (D.side_totals hk l z).1
  have u := D.total_ends
  rw [layout,added D e ports,added D e defect,added D e lower,c]
  refine ⟨?_,?_,?_⟩
  · have j (i) := (labels D hk a i).2.1
    simp_rw [j]
    omega
  · have j (i) := (labels D hk a i).2.2
    simp_rw [j]
    exact D.count_areas hk l z
  · exact (sum_le_sum fun i _ => tariff D hk a i).trans (D.sum_fee hk a).le

theorem exact_sizes (a : Optimal D.A 10) :
    ∃ w ∈ shapeRows, (w : Multiset ℕ)=sizesOf D := by
  have b (q) (m : q ∈ sizesOf D) : q ∈ sizes := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp m
    exact (labels D (by decide) a i).1
  obtain ⟨w,h,e⟩ := collect b
  rw [card_sizes] at h
  exact ⟨w,filtered (how_many D a) h (to_layout D a e),e⟩

end Hex.Honey.Books
