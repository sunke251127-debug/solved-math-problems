import ThirdCore
import SixthTurn

/-! No optimum of order at least three has a sixfold rotation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

theorem no_sixth (hk : 3≤k) (a : Optimal A k) (w : Sixth g) (e : A=A.image g.map) :
    False := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  let h := g.afterSpin g
  have d : D.A=D.A.image h.chart.f := by
    rw [funext h.action]
    exact Pose.spin_keep w.1 w.1 e e
  let p : D.ThirdTurn := ⟨h,w.triangular,d⟩
  obtain ⟨i,b⟩ := p.central_area hk a
  obtain ⟨x,o,u⟩ := p.fixed_cell hk a b
  have v : g.map (g.map x)=x := by
    change h.map x=x at u
    rwa [show h.map=g.map ∘ g.map from Pose.spin_map w.1 w.1] at u
  have t : g.map x=x := by
    refine p.turn.unique ?_ u
    change h.map (g.map x)=g.map x
    rw [show h.map=g.map ∘ g.map from Pose.spin_map w.1 w.1,Function.comp_apply,v]
  have s : D.A=D.A.image g.chart.f := by rw [funext g.action];exact e
  obtain ⟨j,y⟩ := World.place_area (D:=D) (E:=D) s i
  have z : x ∈ i.val := (D.sector i).csub o
  have jx : x ∈ j.val := by
    rw [y]
    exact mem_image.mpr ⟨_,z,(g.action _).trans t⟩
  have eq : j=i := (regions D.rest).unique_cell jx z
  subst j
  let Q := D.sector i
  have r : 1<Q.core.card := by
    change 1<(D.sector i).core.card
    have := p.center_size hk a b
    omega
  have l := w.buried_cell t o (Q.core_flat ⟨_,o⟩).linked r (fun x' n => by
    rw [← g.action]
    exact D.core_move hk a s y n)
  exact (Nat.ne_of_gt (card_pos.mpr l))
    (Q.saturated (D.optimal_compact hk a i) (p.no_defect hk a i)).tree

theorem optimal_rotation (hk : 3≤k) (a : Optimal A k) (u : g.mirror=false)
    (e : A=A.image g.map) :
    g.turn=0 ∨ g.turn=3 ∨ (Triangular g ∧ (k%12=3 ∨ k%12=6)) := by
  have r : g.turn=0 ∨ g.turn=3 ∨ (g.turn=1 ∨ g.turn=5) ∨ (g.turn=2 ∨ g.turn=4) :=
    (by decide : ∀ j : I, j=0 ∨ j=3 ∨ (j=1 ∨ j=5) ∨ (j=2 ∨ j=4)) _
  rcases r with r|r|r|r
  · exact Or.inl r
  · exact Or.inr (.inl r)
  · exact (no_sixth hk a ⟨u,r⟩ e).elim
  exact .inr (.inr ⟨⟨u,r⟩,threefold_residue hk a ⟨g,⟨u,r⟩,e⟩⟩)

theorem threefold_no_half (hk : 3≤k) (a : Optimal A k) (p : Threefold A)
    (u : g.mirror=false) (t : g.turn=3) (e : A=A.image g.map) : False := by
  obtain ⟨h,v,d⟩ := p
  apply no_sixth hk a _ (Pose.spin_keep u v.1 e d)
  refine ⟨rfl,?_⟩
  change g.turn+h.turn=1 ∨ g.turn+h.turn=5
  rcases v.2 with r|r <;> rw [t,r] <;> decide

end Hex.Honey
