import DeltaCompass

/-! Center the histogram by removing the two cells of each contact. A gate of degree d contributes d integers summing to (d-1) times the area. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
theorem breadth_hit (hk : 3≤k) (a : Optimal D.A k) (l : i ∈ D.adjacentAreas t) :
    Holds D i t (D.breadth t i+2) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok l
  exact ⟨_,_,c,D.section_volume hk a l c⟩

theorem breadth_range (hk : 3≤k) (a : Optimal D.A k) (l : i ∈ D.adjacentAreas t) :
    D.breadth t i < D.A.card ∧ (D.breadth t i=0 ↔ D.numRegion t=1) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok l
  refine ⟨D.partial_massAt hk a c.2.1,?_⟩
  have s := D.breadth_hit hk a l
  rw [← two_iff hk a l]
  constructor
  · intro b
    rwa [b,zero_add] at s
  intro g
  have w := one_volume hk a l s g
  omega

theorem off_midpoint (hk : 3≤k) (a : Optimal D.A k) (l : i ∈ D.adjacentAreas t) :
    D.breadth t i+D.breadth t i ≠ D.A.card := by
  obtain ⟨U,c⟩ := D.cutAreas_ok l
  have b := (D.stamp_identity hk a l c).2
  rw [D.section_volume hk a l c,stamp,Nat.add_sub_cancel] at b
  have f := (main_result.2.2 k hk).2.1
  have g := (main_result.2.2 k hk).2.2.1
  rw [← a.2.2.2] at f g
  change (8*D.breadth t i)%35≤_ at b
  have z : (8*D.breadth t i)%35 ≤ 7 := by omega
  by_cases q : 8*D.breadth t i/35 < k <;> omega

noncomputable def widths (t : D.Gate) : Multiset ℕ :=
  (D.adjacentAreas t).val.map (D.breadth t)

theorem widths_card (t : D.Gate) : (D.widths t).card=D.numRegion t := by
  rw [widths,Multiset.card_map]
  exact D.area_card t

theorem widths_sum (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    ((D.widths t).sum:ℤ)=(D.A.card:ℤ)*((D.numRegion t:ℤ)-1) := by
  have v := D.breadth_sum hk a t
  rw [← Nat.cast_sum] at v
  exact v

theorem widths_mem (hk : 3≤k) (a : Optimal D.A k) {m : ℕ} (v : m ∈ D.widths t) :
    m<D.A.card ∧ (m=0 ↔ D.numRegion t=1) ∧ m+m ≠ D.A.card := by
  obtain ⟨j,u,rfl⟩ := Multiset.mem_map.mp v
  have l : j ∈ D.adjacentAreas t := u
  exact ⟨(D.breadth_range hk a l).1,(D.breadth_range hk a l).2,D.off_midpoint hk a l⟩

end World
end Hex.Honey
