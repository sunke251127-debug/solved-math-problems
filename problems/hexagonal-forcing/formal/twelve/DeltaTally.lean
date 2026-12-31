import DeltaWidths
import DeltaExcess

/-! The histogram is a sum over all gates. Only degree-three gates survive subtraction at opposite sizes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta

theorem widths_read (hk : 3≤k) (a : Optimal D.A k) (m : ℕ) :
    (Shores.read D.A (m+2)).card=∑ t, (D.widths t).count m := by
  rw [exact_count hk a,tally]
  refine sum_congr rfl fun t _ => ?_
  have c (i : D.Area) (l : i ∈ D.adjacentAreas t) :
      (if Holds D i t (m+2) then 1 else (0:ℕ))=(if m=D.breadth t i then 1 else 0) := by
    have r := D.breadth_hit hk a l
    have p : Holds D i t (m+2) ↔ m=D.breadth t i :=
      ⟨fun h => Nat.add_right_cancel (one_volume hk a l h r),fun h => h.symm ▸ r⟩
    simp only [p]
  rw [sum_congr rfl c,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,
    widths,Multiset.count_map]
  rfl

theorem widths_pair (hk : 3≤k) (a : Optimal D.A k) (n : D.numRegion t ≠ 3)
    (m : ℕ) (b : 0<m) (r : m<D.A.card) :
    (D.widths t).count m=(D.widths t).count (D.A.card-m) := by
  by_cases e : D.numRegion t=1
  · have w (x : ℕ) (p : 0<x) : x ∉ D.widths t := by
      intro v
      have l := (D.widths_mem hk a v).2.1.mpr e
      omega
    rw [Multiset.count_eq_zero.mpr (w m b),Multiset.count_eq_zero.mpr (w _ (by omega))]
  have u := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  letI : Nonempty D.Area := D.area_non (by omega : 2≤k) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  have v := D.area_pos t
  have d : D.numRegion t=2 := by omega
  have y := D.widths_sum hk a t
  rw [d] at y
  obtain ⟨j,l,q⟩ := Multiset.card_eq_two.mp ((D.widths_card t).trans d)
  rw [q] at y ⊢
  simp at y
  have h : D.A.card-m=j ↔ m=l := by omega
  have g : D.A.card-m=l ↔ m=j := by omega
  change Multiset.count m (j ::ₘ l ::ₘ 0)=Multiset.count _ (j ::ₘ l ::ₘ 0)
  simp only [Multiset.count_cons,Multiset.count_zero,h,g]
  omega

theorem widths_triple (hk : 3≤k) (a : Optimal D.A k) (n : t ∈ D.forks 3) :
    Triple D.A.card (D.widths t) := by
  have d := (D.at_fork 3).mp n
  refine ⟨(D.widths_card t).trans d,?_,?_⟩
  · have y := D.widths_sum hk a t
    rw [d,show ((3:ℕ):ℤ)-1=2 by decide,mul_two] at y
    exact_mod_cast y
  intro m i
  obtain ⟨u,w,g⟩ := D.widths_mem hk a i
  exact ⟨by omega,u,g⟩

noncomputable def peaks : Multiset ℕ :=
  ∑ t ∈ D.forks 3, D.widths t

theorem peaks_count (m : ℕ) :
    D.peaks.count m=∑ t ∈ D.forks 3, (D.widths t).count m := by
  unfold peaks
  exact Multiset.count_sum

theorem peaks_echo (hk : 3≤k) (a : Optimal D.A k) : Echo D.A D.peaks := by
  intro m b r
  rw [D.peaks_count,D.peaks_count,D.widths_read hk a,D.widths_read hk a]
  simp only [Nat.cast_sum,← sum_sub_distrib]
  symm
  refine sum_subset (subset_univ _) ?_
  intro t _ e
  rw [D.widths_pair hk a (mt (D.at_fork 3).mpr e) m b r,sub_self]

end World
end Hex.Honey
