import SizeAlphabet
import TrineCore
import TrineMinus

/-! Local restrictions on incidences at order ten. A negative weight must be at a hub. Three-way terminals must contain a region of one, six or thirteen cells. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

open scoped Classical
variable {D : World} {i r : D.Area} {t : D.Gate}

theorem five_iff (a : Optimal D.A 10) : i.val.card=5 ↔ i ∈ D.hubs := by
  obtain ⟨m,q,d⟩ := labels D (by decide) a i
  rw [D.atHub,← q,← d]
  generalize i.val.card=x at *
  have h : ∀ x ∈ sizes, (x=5 ↔ ports x=4 ∧ defect x=0) := by decide +kernel
  exact h x m

theorem ternary_size (a : Optimal D.A 10) (m : t ∈ D.forks 3) :
    ∃ i ∈ D.adjacentAreas t, i.val.card ∈ [1,6,13] := by
  obtain ⟨i,p,u⟩ := D.ternary_root (by decide) a m
  refine ⟨i,D.at_area.mpr (D.at_joint.mp u).1,?_⟩
  have k := D.residue_two_single trine_tables (by decide) a p m (by decide)
  have z := D.region_list (by decide) a.2.2.1 a.2.2.2 i
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  unfold Region.listed at z
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem at_most_one (D : World) (a : Optimal D.A 10) : (D.forks 3).card≤1 := by
  obtain ⟨q,m⟩ := D.has_mode (by decide) a
  have x := D.mode_necessary trine_tables (by decide) a m
  unfold JunctionRule at x
  omega

theorem restrictions (a : Optimal D.A 10) (m : i ∈ D.adjacentAreas t)
    (p : 2≤D.numRegion t) :
    0≤D.debit i t ∧ D.debit i t≤2 ∧
    (i.val.card=5 → 1≤D.debit i t) ∧ (2≤D.debit i t → i.val.card=5) := by
  have hk : 3≤10 := by decide
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have d := D.separated (by decide) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have g := D.edge_weight hk l z m
  rw [five_iff a]
  unfold World.debit
  refine ⟨by omega,by omega,?_,?_⟩
  · intro b
    have h : D.valence i t ≤ 0 :=
      D.hub_weight d l x y (D.hue_port d m)
        (D.joint_shared (D.at_joint.mpr ⟨D.at_area.mp m,p⟩)) b
    omega
  intro n
  have o : (i,t) ∈ D.losses := D.loss_iff.mpr ⟨m,by omega⟩
  obtain ⟨r,v,_⟩ := D.ternary_root hk a (D.loss_arity hk a o).1
  exact (D.loss_hub trine_tables hk a v o).2.2.2.1

end Hex.Honey.Books
