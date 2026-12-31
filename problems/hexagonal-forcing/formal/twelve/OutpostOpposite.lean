import DeltaTrace
import OutpostBudget

/-! Count a binary edge through its complementary reading. Even when the forward reading repeats a visible central number, the reverse reading certifies a distinct terminal. -/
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

theorem other_width (hk : 3≤k) (a : Optimal D.A k) (n : D.numRegion t≠3)
    (b : 0<m) (e : m ∈ D.widths t) : D.A.card-m ∈ D.widths t := by
  rw [← Multiset.count_pos,← D.widths_pair hk a n m b (D.widths_mem hk a e).1]
  exact Multiset.count_pos.mpr e

theorem flipped (hk : 3≤k) (a : Optimal D.A k)
    (f : D.fee r=3) (g : r ∈ D.adjacentAreas t)
    (h : r ∈ D.adjacentAreas s) (n : t≠s) (e : D.forks 3={t,s})
    (_b : 0<m) (q : m<D.A.card) (v : 0<D.observed (D.A.card-m+2))
    (l : m%35=0) (x : D.A.card-m ∉ D.widths t+D.widths s)
    (w : ∀ z ∈ D.widths t+D.widths s, ¬Shores.Delta.Central z → D.A.card<m+z) :
    D.breadth t r+D.breadth s r+m+D.massAt r≤D.A.card := by
  obtain ⟨u,i,j,y⟩ := D.read_breadth hk a v
  have z : D.A.card-m ∈ D.widths u := Multiset.mem_map.mpr ⟨i,j,y⟩
  have ut : u≠t := by rintro rfl;exact x (Multiset.mem_add.mpr (.inl z))
  have us : u≠s := by rintro rfl;exact x (Multiset.mem_add.mpr (.inr z))
  have k : D.numRegion u≠3 := by
    intro eq
    have mem := (D.at_fork 3).mpr eq
    rw [e] at mem
    simp [ut,us] at mem
  have z' := D.other_width hk a k (by omega) z
  rw [show D.A.card-(D.A.card-m)=m by omega] at z'
  obtain ⟨i,j,rfl⟩ := Multiset.mem_map.mp z'
  have l1 := D.too_wide hk a f g j (u:=u) ut l
    (fun z y => w z (Multiset.mem_add.mpr (.inl y)))
  have p := D.too_wide hk a f h j (u:=u) us l
    (fun z y => w z (Multiset.mem_add.mpr (.inr y)))
  have y := D.fork_separation g h n
  obtain ⟨_,c⟩ := D.cutAreas_ok g
  obtain ⟨_,d⟩ := D.cutAreas_ok h
  have z : r ∉ (D.cutAreas t r ∪ D.cutAreas s r) ∪ D.cutAreas u i := by
    simp only [mem_union,c.2.1,d.2.1,D.misses_center hk a f j l,or_self,not_false_eq_true]
  have o := sum_le_sum_of_subset (f:=D.massAt)
    (subset_univ (insert r ((D.cutAreas t r ∪ D.cutAreas s r) ∪ D.cutAreas u i)))
  rw [sum_insert z,sum_union (disjoint_union_left.mpr ⟨l1,p⟩),sum_union y,
    D.total_massAt hk a] at o
  rw [add_comm _ (D.massAt r)]
  exact o

end World
end Hex.Honey
