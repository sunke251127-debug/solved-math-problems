import TrineMinus

/-! Local data that determine the global multiplicity of three-way
contacts, with special attention to the sign on an incident hub. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

def PanelSize (S : List Pt) (q b : ℕ) :=
  (S.toFinset.card=1 ∧ q=2 ∧ b=2) ∨ (S.toFinset.card=5 ∧ q=4 ∧ b=0) ∨
  (S.toFinset.card=6 ∧ q=4 ∧ b=2) ∨ (S.toFinset.card=8 ∧ q=5 ∧ b=1) ∨
  (S.toFinset.card=13 ∧ q=7 ∧ b=1)

theorem TrineCopy.panel {L : PortList m} {q b j t : ℕ} (a : TrineCopy T A R o D)
    (hk : 3≤k) (best : Optimal D.A k) (v : ListedRegion A R T.block o S)
    (x : PanelSize S q b) (y : ListedPorts A R T.block o S L q j t) :
    ∃ i : D.Area, (D.figures i).D=b ∧ D.PortNumbers i q j t := by
  obtain ⟨i,w⟩ := a.entire_region v
  have c : (D.figures i).q=q ∧ (D.figures i).D=b := by
    have h := D.area_recognize hk best i
    rw [w,D.atHub] at h
    unfold PanelSize at x
    omega
  exact ⟨i,c.2,a.count_ports hk best w c.1 y⟩

namespace World
variable (D : World) {r i : D.Area} {q b j t : ℕ}

/-- A zero in the last slot means no three-way contact was marked. -/
def JunctionMode (v n q : ℕ) : Prop :=
  (D.forks 3).card=v ∧ D.losses.card=n ∧
  ((v=0 ∧ q=0) ∨ (0<v ∧ ∃ r, 0<(D.figures r).D ∧ (D.figures r).q=q))

theorem panel_multiplicity (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (u : D.PortNumbers r q j t) :
    (D.forks 3).card=t := by
  have x := u.2.2
  rw [inter_eq_right.mpr (D.root_near hk a p)] at x
  exact x

theorem plain_panel (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (u : D.PortNumbers r q j 0) : D.JunctionMode 0 0 0 := by
  have c := D.panel_multiplicity hk a p u
  refine ⟨c,?_,.inl ⟨rfl,rfl⟩⟩
  apply Nat.eq_zero_of_not_pos
  intro y
  obtain ⟨⟨i,x⟩,v⟩ := card_pos.mp y
  have := card_pos.mpr (show (D.forks 3).Nonempty from ⟨x,(D.loss_arity hk a v).1⟩)
  omega

theorem ordinary_panel (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (u : D.PortNumbers r q j t) (v : 0<t)
    (z : k%4≠2 ∨ (q≠2 ∧ q≠5) ∨ t≠1) : D.JunctionMode t 0 q := by
  have c := D.panel_multiplicity hk a p u
  refine ⟨c,?_,.inr ⟨v,r,p,u.1⟩⟩
  apply Nat.eq_zero_of_not_pos
  intro y
  have e := D.loss_min hk a (card_pos.mp y)
  obtain ⟨⟨i,x⟩,l⟩ := card_pos.mp y
  obtain ⟨_,_,_,_,f,g⟩ := D.loss_hub T hk a p l
  have := u.1
  omega

theorem signed_panel (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (u : D.PortNumbers r q j 1)
    (d : (D.figures i).D=0) (h : D.PortNumbers i 4 3 1) : D.JunctionMode 1 1 q := by
  have := card_pos.mpr (D.hub_three_joints hk a (D.atHub.mpr ⟨h.1,d⟩) h.2.1)
  have := (D.negative_once hk a).1
  exact ⟨D.panel_multiplicity hk a p u,by omega,.inr ⟨by decide,r,p,u.1⟩⟩

theorem regular_panel (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (u : D.PortNumbers r q j 1)
    (d : (D.figures i).D=0) (h : D.PortNumbers i 4 2 1) : D.JunctionMode 1 0 q := by
  have c := D.panel_multiplicity hk a p u
  refine ⟨c,?_,.inr ⟨by decide,r,p,u.1⟩⟩
  apply Nat.eq_zero_of_not_pos
  intro y
  obtain ⟨⟨l,x⟩,m⟩ := card_pos.mp y
  obtain ⟨v,s,_⟩ := D.loss_branch T hk a p m
  have f := (D.loss_arity hk a m).1
  obtain ⟨z,e⟩ := card_pos.mp (show 0<(D.joint i ∩ D.forks 3).card by rw [h.2.2];decide)
  obtain ⟨b,t⟩ := mem_inter.mp e
  have eq : z=x := card_le_one.mp c.le z t x f
  subst z
  have r : i ∈ D.forkHubs x :=
    mem_inter.mpr ⟨D.at_area.mpr (D.at_joint.mp b).1,D.atHub.mpr ⟨h.1,d⟩⟩
  rw [s,mem_singleton] at r
  have := h.2.1
  subst i
  omega

end World
end Hex.Honey
