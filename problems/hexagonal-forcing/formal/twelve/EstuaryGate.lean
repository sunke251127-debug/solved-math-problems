import EstuaryPool
import EstuaryFlow

/-! Orders up to thirteen outside order ten have no negative incidence and at most one ternary terminal. The individual fee determines the sum of debits of a numbered area. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

def Short (k : ℕ) := 3≤k ∧ k≤13 ∧ k≠10

theorem small_junctions (s : Short k) (a : Optimal D.A k) :
    (D.forks 3).card≤1 ∧ D.losses.card=0 := by
  obtain ⟨j,v,h⟩ := s
  obtain ⟨q,m⟩ := D.has_mode (by omega) a
  have x := D.mode_necessary trine_tables (by omega) a m
  unfold JunctionRule at x
  omega

theorem at_five (hk : 3≤k) (a : Optimal D.A k) : i.val.card=5 ↔ i ∈ D.hubs := by
  obtain ⟨m,q,d⟩ := labels D hk a i
  rw [D.atHub,← q,← d]
  generalize i.val.card=x at *
  have h : ∀ x ∈ sizes, (x=5 ↔ ports x=4 ∧ defect x=0) := by decide +kernel
  exact h x m

theorem bounded (s : Short k) (a : Optimal D.A k) (m : i ∈ D.adjacentAreas t)
    (p : 2≤D.numRegion t) :
    0≤D.debit i t ∧ D.debit i t≤1 ∧ (i.val.card=5 → 1≤D.debit i t) := by
  have hk := s.1
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have d := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have g := D.edge_weight hk l z m
  rw [at_five hk a]
  unfold World.debit
  refine ⟨by omega,?_,?_⟩
  · by_contra! h
    have o : (i,t) ∈ D.losses := D.loss_iff.mpr ⟨m,by omega⟩
    have v := card_pos.mpr (show D.losses.Nonempty from ⟨_,o⟩)
    exact (Nat.ne_of_gt v) (small_junctions s a).2
  intro b
  have h : D.valence i t ≤ 0 :=
    D.hub_weight d l x y (D.hue_port d m)
      (D.joint_shared (D.at_joint.mpr ⟨D.at_area.mp m,p⟩)) b
  omega

def due (p : Roll) (j : ℕ) :=
  2*measure p j+6-ports (atSize (widths p) j)-4*defect (atSize (widths p) j)

variable {p : Roll} {P : Numbering D (widths p)}

theorem assessed (b : Assigned P) (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (due p (P.idx i):ℤ)=D.demand i := by
  obtain ⟨_,u,v⟩ := labels D hk a i
  have d := D.demand_pos hk a i
  rw [due,b i,P.cell,u,v]
  have := D.fee_cast hk a i
  rw [World.demand] at d ⊢
  omega

theorem below_due (b : Assigned P) (hk : 3≤k) (a : Optimal D.A k)
    (m : i ∈ D.adjacentAreas t) : (D.debit i t).toNat≤due p (P.idx i) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have u : D.debit i t≤D.demand i := by
    rw [← D.area_debit hk l z]
    exact single_le_sum (f:=D.debit i)
      (fun _ h => (D.debit_range hk l z (D.at_area.mpr h)).1) (D.at_area.mp m)
  have := assessed b hk a i
  omega

end Estuary

end Hex.Honey.Books
