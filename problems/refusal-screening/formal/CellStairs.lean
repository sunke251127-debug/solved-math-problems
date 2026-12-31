import CellMass
import CellMiddle
import RouteWeave

/-! A finite three-layer staircase at every choice of the two end
sizes and the budget. Zero multiplicities require no route vertices. -/
namespace Screening.Cells
open Finset Layers Layers.Seat

abbrev Stairs (a b K : ℕ) := World3 (Fin a) (Crowd a b K) (Fin b)

set_option synthInstance.maxSize 2048

def stairs (a b K : ℕ) : Layers.Net (Stairs a b K) :=
  weave (fun z => z.1) (fun z j => z.2.1 = j)

def prefixOf (n k : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < k

theorem prefix_card (n k : ℕ) : (prefixOf n k).card ≤ k := by
  have e : ∀ z ∈ prefixOf n k, (z : Fin n).val ∈ range k :=
    fun _ m => mem_range.mpr (mem_filter.mp m).2
  have z : Set.MapsTo Fin.val (↑(prefixOf n k) : Set (Fin n)) (↑(range k) : Set ℕ) :=
    fun x hx => e x hx
  exact (card_le_card_of_injOn Fin.val z Fin.val_injective.injOn).trans (card_range k).le

variable {a b K : ℕ}

theorem stairs_route (z : Crowd a b K) :
    (stairs a b K).route (L z.1) (M z) (R z.2.1) :=
  ⟨z,z.2.1,rfl,rfl,rfl,rfl⟩

theorem stairs_active (z : Crowd a b K) : 2*(z.1.val+z.2.1.val) < K :=
  (mass_pos _ _ _ _ _).mp (Nat.zero_lt_of_lt z.2.2.isLt)

theorem stairs_cut (z : Crowd a b K) :
    ∃ T : Finset (Stairs a b K), T.card ≤ K ∧ Blocks (stairs a b K) T ∧
        L z.1 ∉ T ∧ R z.2.1 ∉ T := by
  rcases z with ⟨i,j,k⟩
  have hj : 2*(i.val+j.val) < K := (mass_pos _ _ _ _ _).mp (Nat.zero_lt_of_lt k.isLt)
  let A := prefixOf a (width a K j.val)
  let B := prefixOf b (width b K i.val)
  let P : Finset (Stairs a b K) := (A.erase i).image L
  let Q : Finset (Stairs a b K) := (B.erase j).image R
  let Z : Finset (Stairs a b K) :=
    univ.image (fun t : Fin (mass a b K i.val j.val) => M ⟨i,j,t⟩)
  have ia : i ∈ A := mem_filter.mpr ⟨mem_univ _,(width_iff _ _ _ _).mpr
    ⟨i.isLt,by omega⟩⟩
  have jb : j ∈ B := mem_filter.mpr ⟨mem_univ _,(width_iff _ _ _ _).mpr ⟨j.isLt,hj⟩⟩
  have pa : P.card+1 ≤ width a K j.val :=
    (Nat.add_le_add_right card_image_le 1).trans ((card_erase_add_one ia).le.trans
      (prefix_card _ _))
  have qb : Q.card+1 ≤ width b K i.val :=
    (Nat.add_le_add_right card_image_le 1).trans ((card_erase_add_one jb).le.trans
      (prefix_card _ _))
  have zc : Z.card ≤ K+2-width b K i.val-width a K j.val := by
    have q : Z.card ≤ mass a b K i.val j.val := card_image_le.trans (card_fin _).le
    rwa [mass,if_pos hj] at q
  refine ⟨P ∪ Q ∪ Z,?_,?_,?_,?_⟩
  · have u := card_union_le (P ∪ Q) Z
    have v := card_union_le P Q
    have pos : 0 < mass a b K i.val j.val := Nat.zero_lt_of_lt k.isLt
    rw [mass,if_pos hj] at pos
    omega
  · apply weave_cut
    rintro ⟨x,y,t⟩ w rfl
    have xy : 2*(x.val+y.val)<K :=
      (mass_pos _ _ _ _ _).mp (Nat.zero_lt_of_lt t.isLt)
    by_cases e : x=i
    · subst x
      by_cases d : y=j
      · subst y
        exact .inr (.inl (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ t)))))
      have hy : y ∈ B := mem_filter.mpr ⟨mem_univ _,(width_iff _ _ _ _).mpr ⟨y.isLt,xy⟩⟩
      exact .inr (.inr (mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image_of_mem R (mem_erase.mpr ⟨d,hy⟩)))))))
    by_cases u : 2*(x.val+j.val)<K
    · have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _,(width_iff _ _ _ _).mpr
        ⟨x.isLt,by omega⟩⟩
      exact .inl (mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_image_of_mem L (mem_erase.mpr ⟨e,hx⟩))))))
    have d : y ≠ j := by intro r; subst y; contradiction
    have hy : y ∈ B := mem_filter.mpr ⟨mem_univ _,(width_iff _ _ _ _).mpr
      ⟨y.isLt,by omega⟩⟩
    exact .inr (.inr (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image_of_mem R (mem_erase.mpr ⟨d,hy⟩)))))))
  · simp [P,Q,Z,L,R,M]
  · simp [P,Q,Z,L,R,M]

end Screening.Cells
