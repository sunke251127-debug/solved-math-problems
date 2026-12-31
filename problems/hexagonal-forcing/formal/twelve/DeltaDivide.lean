import DeltaOutside

/-! A width absent at both trivalent gates and too large to be contained in any of their four arms must fit in the mass remaining at the central region. -/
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

theorem fork_separation (g : r ∈ D.adjacentAreas t)
    (h : r ∈ D.adjacentAreas s) (n : t≠s) :
    Disjoint (D.cutAreas t r) (D.cutAreas s r) := by
  obtain ⟨U,c⟩ := D.cutAreas_ok g
  obtain ⟨V,d⟩ := D.cutAreas_ok h
  apply D.sides_apart c d
  · exact fun l => n (((d.2.2 r t (D.at_area.mp g)).mp l).resolve_left d.2.1).2
  exact fun l => n.symm (((c.2.2 r s (D.at_area.mp h)).mp l).resolve_left c.2.1).2

theorem fits_outside (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (g : r ∈ D.adjacentAreas t)
    (h : r ∈ D.adjacentAreas s) (n : t≠s)
    (v : 0<(Shores.read D.A (m+2)).card) (b : m%35=0)
    (e : m ∉ D.widths t+D.widths s)
    (w : ∀ z ∈ D.widths t+D.widths s, ¬Shores.Delta.Central z → D.A.card<m+z) :
    D.breadth t r+D.breadth s r+m+D.massAt r≤D.A.card := by
  obtain ⟨u,i,j,rfl⟩ := D.read_breadth hk a v
  have x : D.breadth u i ∈ D.widths u := Multiset.mem_map.mpr ⟨i,j,rfl⟩
  have l := D.too_wide hk a f g j (u:=u)
    (by rintro rfl;exact e (Multiset.mem_add.mpr (.inl x))) b
    (fun z y => w z (Multiset.mem_add.mpr (.inl y)))
  have p := D.too_wide hk a f h j (u:=u)
    (by rintro rfl;exact e (Multiset.mem_add.mpr (.inr x))) b
    (fun z y => w z (Multiset.mem_add.mpr (.inr y)))
  have y := D.fork_separation g h n
  obtain ⟨_,c⟩ := D.cutAreas_ok g
  obtain ⟨_,d⟩ := D.cutAreas_ok h
  have z : r ∉ (D.cutAreas t r ∪ D.cutAreas s r) ∪ D.cutAreas u i := by
    simp only [mem_union,c.2.1,d.2.1,D.misses_center hk a f j b,or_self,not_false_eq_true]
  have o := sum_le_sum_of_subset (f:=D.massAt)
    (subset_univ (insert r ((D.cutAreas t r ∪ D.cutAreas s r) ∪ D.cutAreas u i)))
  rw [sum_insert z,sum_union (disjoint_union_left.mpr ⟨l,p⟩),sum_union y,
    D.total_massAt hk a] at o
  rw [add_comm _ (D.massAt r)]
  exact o

end World
end Hex.Honey
