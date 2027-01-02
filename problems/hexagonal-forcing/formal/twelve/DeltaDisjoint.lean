import DeltaFan

/-! Disjointness of two terminal-side cuts facing outwards. A union of whole connected components is detected by summing the projection columns. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
variable {s : D.Gate} {U Y : Finset D.Gate} {V W : Finset D.Area}

theorem cluster_hit (g : ∀ j, ∀ x ∈ D.split.neighbors j, x ∈ U ↔ j ∈ V)
    (t : D.Gate) :
    ((∑ x ∈ U, ((D.numRegion x:ℤ)-1)) + if t ∈ U then 1 else 0) = V.card := by
  have z (i : D.Area) : D.split.neighbors i ∩ U=if i∈V then D.split.neighbors i else ∅ := by
    ext x
    by_cases e : x ∈ D.split.neighbors i
    · by_cases b : i ∈ V <;> simp [e,g i x e,b]
    split <;> simp [e]
  have w := D.balance_sum U (D.beacon t)
  simp only [D.beacon_col,sum_add_distrib,sum_ite_eq,z] at w
  have f (i : D.Area) :
      (∑ x ∈ (if i ∈ V then D.split.neighbors i else ∅), D.beacon t i x)=
        if i ∈ V then 1 else 0 := by
    split <;> simp [D.beacon_row]
  simp only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at w
  exact w

theorem sides_apart (e : D.IsCut i t U V) (f : D.IsCut j u Y W)
    (b : t ∉ Y) (d : u ∉ U) : Disjoint V W := by
  have z : ∀ k, ∀ x ∈ D.split.neighbors k, x ∈ U ∩ Y ↔ k ∈ V ∩ W := by
    intro k x m
    rw [mem_inter,mem_inter]
    constructor
    · rintro ⟨p,q⟩
      exact ⟨((e.2.2 k x m).mp p).resolve_right (fun h => b (h.2 ▸ q)),
        ((f.2.2 k x m).mp q).resolve_right (fun h => d (h.2 ▸ p))⟩
    exact fun h => ⟨(e.2.2 k x m).mpr (.inl h.1),(f.2.2 k x m).mpr (.inl h.2)⟩
  refine disjoint_left.mpr fun k g h => ?_
  let x : D.Gate := ⟨D.route k t.val,D.route_top k t.property⟩
  have v := (D.near k x).mp (D.route_site k t.val)
  have p := (z k x v).mpr (mem_inter.mpr ⟨g,h⟩)
  have l := D.cluster_hit z x
  have r := D.cluster_hit z t
  rw [if_pos p] at l
  rw [if_neg (fun w => b (mem_inter.mp w).2)] at r
  omega

theorem outward (h : u≠t) (a : D.IsCut i t U V) (b : D.IsCut j u Y W)
    (d : t ∉ Y) (m : u ∈ U) :
    ∃ k ∈ D.adjacentAreas t, k≠i ∧ Disjoint (D.cutAreas t k) W := by
  have v := D.beacon_col u t
  have x : ∃ k ∈ D.adjacentAreas t, D.beacon u k t≠1 := by
    by_contra! n
    rw [sum_congr rfl n,sum_const,nsmul_eq_mul,mul_one,D.area_card,if_neg h] at v
    omega
  obtain ⟨k,y,w⟩ := x
  obtain ⟨F,c⟩ := D.cutAreas_ok y
  have n : k≠i := by
    rintro rfl
    exact w ((D.beacon_hit y a u).trans (if_pos m))
  exact ⟨k,y,n,D.sides_apart c b d (fun l => w ((D.beacon_hit y c u).trans (if_pos l)))⟩

end World
end Hex.Honey
