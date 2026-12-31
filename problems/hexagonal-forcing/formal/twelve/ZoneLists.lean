import AreaRead

/-! Recover all zones from connected, mutually disjoint lists of the right total length. No negative connectivity certificates are needed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

theorem connected_inside (a : B ⊆ A) (w : Meets B) (b : B.Nonempty) :
    ∃ i : Zone A, B ⊆ i.val := by
  obtain ⟨p,h⟩ := b
  refine ⟨⟨component A p,mem_image_of_mem _ (a h)⟩,?_⟩
  intro q i
  apply in_component.mpr
  refine ⟨a i,fun P c u => w P ?_ p h u q i⟩
  exact fun _ x _ y => c _ (a x) _ (a y)

theorem zones_by_sum [Fintype α] (F : α → Finset Pt)
    (a : ∀ i, F i ⊆ A) (w : ∀ i, Meets (F i)) (b : ∀ i, (F i).Nonempty)
    (d : ∀ i j, i≠j → Disjoint (F i) (F j))
    (m : (∑ i, (F i).card)=A.card) (n : Fintype.card α=Fintype.card (Zone A)) :
    ∃ e : α ≃ Zone A, ∀ i, (e i).val=F i := by
  have eq : univ.biUnion F=A := by
    have r : (univ.biUnion F).card=∑ i,(F i).card :=
      card_biUnion fun i _ j _ t => d i j t
    refine eq_of_subset_of_card_le ?_ (r.trans m).ge
    intro p u
    obtain ⟨i,_,x⟩ := mem_biUnion.mp u
    exact a i x
  choose z sub using fun i => connected_inside (a i) (w i) (b i)
  have all {p : Pt} (h : p ∈ A) : ∃ i, p ∈ F i := by
    rw [← eq] at h
    obtain ⟨i,_,v⟩ := mem_biUnion.mp h
    exact ⟨i,v⟩
  have toZone {p : Pt} {i} {x : Zone A} (h : p ∈ F i) (g : p ∈ x.val) : z i=x :=
    (regions A).unique_cell (sub i h) g
  have surj : Function.Surjective z := by
    intro j
    obtain ⟨p,h⟩ := (regions A).non j
    obtain ⟨i,v⟩ := all (zone_sub j h)
    exact ⟨i,toZone v h⟩
  have bij := (Fintype.bijective_iff_surjective_and_card z).mpr ⟨surj,n⟩
  refine ⟨Equiv.ofBijective z bij,fun i => Subset.antisymm ?_ (sub i)⟩
  intro p h
  obtain ⟨j,v⟩ := all (zone_sub (z i) h)
  exact (bij.1 (toZone (x:=z i) v h)) ▸ v

end Hex.Honey
