import SplitHighPanel

/-! Summing over the disjoint classes of witness points. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable {B : ℕ}

theorem side_split (w : Tests E C) (m : {a,v} ∈ E) :
    (∑ j ∈ C {a,v}, side E C a v j) = (∑ j ∈ vacant E C a v, side E C a v j)
      + ∑ j ∈ arm E v a, side E C a v j := by
  have s : arm E v a ⊆ C {a,v} := fun _ h => arm_mem w m h
  have q : vacant E C a v ⊆ C {a,v} \ arm E v a := by
    intro j p
    obtain ⟨b,n⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨b,fun h => n (mem_union_right _ (mem_sdiff.mp h).1)⟩
  rw [← sum_sdiff s,← sum_sdiff q]
  have z : (∑ j ∈ (C {a,v} \ arm E v a) \ vacant E C a v, side E C a v j)=0 := by
    apply sum_eq_zero
    intro j p
    obtain ⟨h,n⟩ := mem_sdiff.mp p
    obtain ⟨r,k⟩ := mem_sdiff.mp h
    have na : j ≠ a := fun eq => disjoint_left.mp (w.avoid _ m) (by simp [eq]) r
    have mem : j ∈ nbr E a := by
      by_contra l
      have q1 : j ∉ nbr E a ∪ nbr E v := by
        intro y
        exact k (mem_sdiff.mpr ⟨(mem_union.mp y).resolve_left l,by simp [na,l]⟩)
      exact n (mem_sdiff.mpr ⟨r,q1⟩)
    simp [side,bonus,share,mem]
  rw [z,zero_add]

theorem wind_sum (p : Panel E T C B) (m : {a,v} ∈ E) :
    ((vacant E C a v).card:ℚ) * wind (patch C {a,v}).card B ≤
      (∑ j ∈ vacant E C a v, side E C a v j) + ∑ j ∈ vacant E C a v, side E C v a j := by
  rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j jm
  have notin := (mem_sdiff.mp jm).2
  have na : j ∉ nbr E a := fun h => notin (mem_union_left _ h)
  have nv : j ∉ nbr E v := fun h => notin (mem_union_right _ h)
  have b : far E C {a,v} j ≤ B := (card_le_card sdiff_subset).trans (p.lim j)
  simp only [side,share,na,nv,↓reduceIte,pair_comm v a]
  exact wind_lower (p.high m) (by positivity) (by exact_mod_cast b)

theorem tie_sum (p : Panel E T C B) (m : {a,v} ∈ E) (aa : 2 ≤ deg E a) :
    ((arm E v a).card:ℚ) *
        tie (patch C {a,v}).card (deg E a) ((B:ℚ)-deg E v) ≤
    ∑ j ∈ arm E v a, side E C a v j := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j jm
  obtain ⟨n,g⟩ := mem_sdiff.mp jm
  obtain ⟨ab,ay⟩ := far_cap p m n
  have u : j ∉ nbr E a := fun e => g (mem_insert_of_mem e)
  simp only [side,share,u,n,show deg E a≠1 by omega,↓reduceIte,false_and]
  exact tie_lower (p.high m) (by positivity) (by positivity)
    (le_sub_iff_add_le.mpr (by exact_mod_cast ab)) (by exact_mod_cast ay)

theorem leaf_sum (p : Panel E T C B) (m : {a,v} ∈ E) (aa : deg E a = 1) :
    ((deg E v:ℚ)-(leaves E v).card) *
        heavy (patch C {a,v}).card ((B:ℚ)-deg E v) ≤
    ∑ j ∈ arm E v a, side E C a v j := by
  have l : a ∈ leaves E v := mem_filter.mpr ⟨pair_left m,aa⟩
  have s : nbr E v \ leaves E v ⊆ arm E v a := by
    intro j jm
    obtain ⟨n,g⟩ := mem_sdiff.mp jm
    refine mem_sdiff.mpr ⟨n,fun h => ?_⟩
    rcases mem_insert.mp h with rfl|h
    · exact g l
    exact no_loop p.cover v ((leaf_unique l h) ▸ n)
  have z : (∑ j ∈ arm E v a \ (nbr E v \ leaves E v), side E C a v j) = 0 := by
    refine sum_eq_zero fun j jm => ?_
    obtain ⟨h,k⟩ := mem_sdiff.mp jm
    obtain ⟨n,g⟩ := mem_sdiff.mp h
    have m1 : j ∈ leaves E v := Classical.byContradiction fun ne => k (mem_sdiff.mpr ⟨n,ne⟩)
    have u : j ∉ nbr E a := fun e => g (mem_insert_of_mem e)
    simp [side,bonus,share,aa,(mem_filter.mp m1).2,n,u]
  have w : ((nbr E v \ leaves E v).card:ℚ) + (leaves E v).card = deg E v := by
    exact_mod_cast card_sdiff_add_card_eq_card (show leaves E v ⊆ nbr E v from filter_subset _ _)
  rw [← sum_sdiff s,z,zero_add,← eq_sub_of_add_eq w,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j jm
  obtain ⟨n,g⟩ := mem_sdiff.mp jm
  have u : j ∉ nbr E a := fun e => (mem_sdiff.mp (s jm)).2 (mem_insert_of_mem e)
  have j2 : 2 ≤ deg E j := by
    have a1 := pos_left (adjacent.mp (flip.mp n))
    have a2 : deg E j ≠ 1 := fun e => g (mem_filter.mpr ⟨n,e⟩)
    omega
  obtain ⟨ab,ay⟩ := far_cap p m n
  simp only [side,share,u,n,aa,show deg E j≠1 by omega,↓reduceIte,and_false,Nat.cast_one]
  exact heavy_lower (p.high m) (le_sub_iff_add_le.mpr (by exact_mod_cast ab)) ay j2

end Screening.Split.High
