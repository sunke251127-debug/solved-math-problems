import CutBalance
import SizeAlphabet

/-! Cell volumes on a terminal side. Local mass includes two cells per port. A cut accounts for precisely two further cells on the parent interface. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

noncomputable def massAt (i : D.Area) := i.val.card+2*(D.figures i).q

noncomputable def sectionCells (U : Finset D.Gate) (V : Finset D.Area) :=
  D.split.C.merge V ∪ D.terminals.merge U

variable {U : Finset D.Gate} {V : Finset D.Area}

theorem section_card (U : Finset D.Gate) (V : Finset D.Area) :
    (D.sectionCells U V).card=(∑ i ∈ V, i.val.card)+(∑ t ∈ U, (D.room t.val).card) := by
  rw [sectionCells,card_union_of_disjoint
    (D.split.dis.mono (D.split.C.merge_sub V) (D.terminals.merge_sub U)),
    D.split.C.card,D.terminals.card]
  rfl

theorem total_massAt (hk : 3≤k) (a : Optimal D.A k) :
    ∑ i, D.massAt i=D.A.card := by
  rw [D.area_size]
  simp only [massAt,sum_add_distrib,← mul_sum]
  rw [← D.all_links,mul_sum]
  exact congrArg _ (sum_congr rfl (fun t _ =>
    (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1.symm))

theorem cut_edges (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    ∑ x ∈ U, D.numRegion x=(∑ j ∈ V, (D.figures j).q)+1 := by
  have w := D.cut_formula h c (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,D.area_card] at w
  change (1:ℤ)=(∑ x ∈ U, (D.numRegion x:ℤ)) - ∑ j ∈ V, ((D.figures j).q:ℤ) at w
  have s := (sub_eq_iff_eq_add.mp w.symm).trans (add_comm ..)
  exact_mod_cast s

theorem section_volume (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    (D.sectionCells U V).card=(∑ j ∈ V, D.massAt j)+2 := by
  rw [D.section_card]
  simp only [massAt,sum_add_distrib,(fun t => (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1),
    ← mul_sum,D.cut_edges h c]
  omega

theorem partial_massAt (hk : 3≤k) (a : Optimal D.A k) (h : i ∉ V) :
    (∑ j ∈ V, D.massAt j)<D.A.card := by
  have l : 0<D.massAt i := by
    have v := card_pos.mpr ((regions D.rest).non i)
    change 0< i.val.card at v
    unfold massAt
    omega
  have r : (∑ j ∈ insert i V, D.massAt j)≤∑ j, D.massAt j :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert h,D.total_massAt hk a] at r
  omega

end Hex.Honey.World
