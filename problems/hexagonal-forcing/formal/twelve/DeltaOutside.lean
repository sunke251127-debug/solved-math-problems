import DeltaDisjoint
import DeltaSeat
import DeltaShards

/-! An observed zero-class width misses the positive region. If it is too large for any arm of a three-way gate it must be disjoint from that entire gate on the central side. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {m : ℕ} {r : D.Area} {s : D.Gate}

theorem read_breadth (hk : 3≤k) (a : Optimal D.A k)
    (v : 0<(Shores.read D.A (m+2)).card) :
    ∃ u : D.Gate, ∃ j ∈ D.adjacentAreas u, D.breadth u j=m := by
  rw [D.widths_read hk a] at v
  by_contra! y
  have e (u : D.Gate) (_ : u ∈ univ) : (D.widths u).count m=0 := by
    refine Multiset.count_eq_zero.mpr fun b => ?_
    obtain ⟨j,h,z⟩ := Multiset.mem_map.mp b
    exact y _ _ h z
  rw [sum_eq_zero e] at v
  omega

theorem misses_center (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (h : i ∈ D.adjacentAreas u) (b : D.breadth u i%35=0) :
    r ∉ D.cutAreas u i := by
  obtain ⟨Y,c⟩ := D.cutAreas_ok h
  intro m
  have v := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _) m
  have x := (D.stamp_identity hk a h c).1
  rw [D.section_volume hk a h c,stamp,Nat.add_sub_cancel] at x
  have z : 8*D.breadth u i%35=0 := by rw [Nat.mul_mod,b,mul_zero,Nat.zero_mod]
  unfold breadth at z
  have := (D.debit_fee hk a h).1
  omega

theorem apart_sum (hk : 3≤k) (a : Optimal D.A k)
    (g : Disjoint (D.cutAreas u i) (D.cutAreas t j)) :
    D.breadth u i+D.breadth t j≤D.A.card := by
  rw [breadth,breadth,← sum_union g,← D.total_massAt hk a]
  exact sum_le_sum_of_subset (subset_univ _)

theorem too_wide (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (g : r ∈ D.adjacentAreas t) (h : i ∈ D.adjacentAreas u)
    (n : u≠t) (b : D.breadth u i%35=0)
    (w : ∀ z ∈ D.widths t, ¬Shores.Delta.Central z → D.A.card<D.breadth u i+z) :
    Disjoint (D.cutAreas t r) (D.cutAreas u i) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok g
  obtain ⟨Y,d⟩ := D.cutAreas_ok h
  have y : t ∉ Y := fun l => ((d.2.2 r t (D.at_area.mp g)).mp l).elim
      (D.misses_center hk a f h b) (fun v => n v.2.symm)
  by_cases v : u ∈ U
  · obtain ⟨j,l,q,m⟩ := D.outward n c d y v
    have z : D.breadth t j ∈ D.widths t := Multiset.mem_map.mpr ⟨j,l,rfl⟩
    have p := D.outer_mark hk a f g q l
    have s : ¬Shores.Delta.Central (D.breadth t j) := by
      simp only [Nat.mul_mod (8:ℕ) (D.breadth t j) 35] at p
      unfold Shores.Delta.Central
      omega
    exact False.elim ((D.apart_sum hk a m.symm).not_gt (w _ z s))
  exact D.sides_apart c d y v

end World
end Hex.Honey
