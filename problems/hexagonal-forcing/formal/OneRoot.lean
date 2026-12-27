import BalancedTree
import MenuResult
import Deficit

/-! With one unit of slack, all other regions are ordinary.
Zero-weight incidences at the root locate the odd incoming branches. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

noncomputable def zeroPorts (i : D.Area) :=
  (D.joint i).filter fun t => D.valence i t=0

theorem root_counts (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (b : D.Binary) (i : D.Area) :
    ((D.zeroPorts i).card:ℤ)=D.demand i := by
  have e (t) (m : t ∈ D.joint i) :
      D.debit i t=if D.valence i t=0 then 1 else 0 := by
    obtain ⟨h,_,u,_⟩ := D.edge_weight hk l z (D.at_area.mpr (D.at_joint.mp m).1)
    have g := b t
    rw [D.area_card] at g
    unfold debit
    split <;> omega
  rw [← D.shared_debit hk l z,sum_congr rfl e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

structure Rooted (r : D.Area) : Prop where
  sep : D.Separated
  binary : D.Binary
  weight : ∀ t, (∑ i ∈ D.adjacentAreas t, D.valence i t)=1
  kind : ∀ i, i ≠ r → D.StandardHub i ∨ D.StandardSix i
  small : ∀ i, i ∈ D.hubs → D.HubRows i
  big : ∀ i, D.StandardSix i → D.SmallRows i ∨ D.LargeRows i

theorem unique_gap (a : Optimal D.A (4*n+4)) : ∃! r : D.Area, D.gap r=1 := by
  have hk : 3 ≤ 4*n+4 := by omega
  have l : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have y := D.gaps hk l z
  rw [show (4*n+4-3)%4=1 by omega] at y
  have u (i) := (D.gap_rule hk l z i).1
  obtain ⟨r,_,d⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i,D.gap i) ≠ 0 by omega)
  rw [← add_sum_erase _ _ (mem_univ r)] at y
  have g := sum_nonneg (s:=univ.erase r) (fun i _ => u i)
  have := u r
  refine ⟨r,by omega,fun i e => ?_⟩
  by_contra t
  have := single_le_sum (f:=D.gap) (fun j _ => u j) (mem_erase.mpr ⟨t,mem_univ i⟩)
  omega

theorem one_root (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    D.Rooted r ∧ Fintype.card D.Area=2*n+1 ∧ D.BalTree univ ∧
    (D.zeroPorts r).card+(D.figures r).q=8 ∧
    (D.figures r).D=0 ∧
    ((D.figures r).q=4 ∨ (D.figures r).q=6 ∨ (D.figures r).q=8) := by
  have hk : 3 ≤ 4*n+4 := by omega
  have e := a.2.2.1
  have h := a.2.2.2
  have l : Lower (OrderStates D.le) (4*n+4) := e ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min e h).2.1
  have f (i) := D.no_defects hk l z (by omega) i
  have m := D.count_areas hk l z
  rw [sum_eq_zero (fun i _ => f i)] at m
  have d := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have b : D.Binary := by
    intro t
    obtain ⟨_,v,_,_,w⟩ := D.six_cells hk e h t
    rw [D.area_card]
    have := w (by omega)
    omega
  have w := D.root_counts hk l z b r
  rw [demand,f,g] at w
  refine ⟨⟨d,b,D.valence_total d x y,?_,fun _ => D.hub_rows hk a,fun i s =>
    D.six_rows hk a s (D.joint_exists (by omega) i)⟩,by omega,
    D.balanced_start (by omega) l z,by omega,f r,?_⟩
  · intro i v
    have s := D.gaps hk l z
    rw [show (4*n+4-3)%4=1 by omega,← add_sum_erase _ _ (mem_univ r)] at s
    have := single_le_sum (f:=D.gap) (fun j _ => (D.gap_rule hk l z j).1)
      (mem_erase.mpr ⟨v,mem_univ i⟩)
    have u := D.gap_rule hk l z i
    exact u.2.2 (by have := u.1;omega)
  have c := D.region_list hk e h r
  have := f r
  unfold Region.listed at c
  omega

end Hex.Honey.World
