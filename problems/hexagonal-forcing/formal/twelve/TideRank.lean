import CutLoad

/-! Root the incidence tree at any terminal. The constant-shift identity counts the projections onto each terminal. The resulting rank formula is valid without an optimality hypothesis. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

noncomputable def beacon (t : D.Gate) (i : D.Area) (x : D.Gate) : ℤ :=
  if D.route i t.val=x.val then 1 else 0

theorem beacon_row (t : D.Gate) (i : D.Area) :
    ∑ x ∈ D.split.neighbors i, D.beacon t i x=1 := by
  let x : D.Gate := ⟨D.route i t.val,D.route_top i t.property⟩
  have h := (D.near i x).mp (D.route_site i t.val)
  rw [sum_eq_single_of_mem x h,beacon,if_pos (show D.route i t.val=x.val from rfl)]
  intro y _ n
  exact if_neg fun e => n (Subtype.ext e.symm)

theorem beacon_col (t x : D.Gate) :
    (∑ j ∈ D.adjacentAreas x, D.beacon t j x)=
      (D.numRegion x:ℤ)-1+(if t=x then 1 else 0) := by
  let f := fun b : D.Block => decide (b=x.val)
  obtain ⟨d,e⟩ := D.constant_shift _ (fun j => D.retract j f)
  have aux (s : D.Gate) : (∑ j ∈ D.adjacentAreas x, D.beacon s j x)=
      (if s=x then (1:ℤ) else 0)+d := by
    refine (sum_subset (subset_univ _) ?_).trans ?_
    · intro j _ n
      unfold beacon
      refine if_neg fun u => n (D.at_area.mpr ((D.near ..).mp ?_))
      rw [← u]
      exact D.route_site j s.val
    simpa only [f,beacon,bitZ,decide_eq_true_eq,Subtype.val_inj] using e s.val
  have v := aux x
  have z : (∑ j ∈ D.adjacentAreas x, D.beacon x j x)=(D.numRegion x:ℤ) := by
    rw [sum_congr rfl (g:=fun _ => (1:ℤ)) (fun j m =>
        (show D.beacon x j x=1 from if_pos (D.route_self ((D.near j x).mpr (D.at_area.mp m))))),
        sum_const,nsmul_eq_mul,mul_one,D.area_card]
  rw [if_pos rfl,z] at v
  rw [aux]
  omega

theorem shore_rank {U : Finset D.Gate} {V : Finset D.Area}
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    (∑ x ∈ U, ((D.numRegion x:ℤ)-1))=(V.card:ℤ) := by
  have b := D.cut_formula h c (D.beacon t)
  simp only [D.beacon_col,D.beacon_row,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one] at b
  have v : D.beacon t i t=1 :=
    if_pos (D.route_self ((D.near i t).mpr (D.at_area.mp h)))
  rw [v] at b
  simp only [sum_ite_eq,c.1,if_true] at b
  omega

end Hex.Honey.World
