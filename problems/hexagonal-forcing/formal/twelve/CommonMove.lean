import MirrorOrigin
import HalfMiddle

/-! An invariant lattice point is transported by every lattice chart. A fixed shared edge prevents a fixed lattice point even outside the patch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def HasPoint (A : Finset Pt) : Prop := ∃ p, Common A p

theorem Common.move (u : Common A p) (g : Pose) : Common (A.image g.map) (g.map p) := by
  intro h e
  rw [← funext g.action,← funext h.action] at e
  let F := g.chart.inverse.comp (h.chart.comp g.chart)
  obtain ⟨v,t⟩ := F.poses
  have y : A=A.image v.map := by
    rw [← t]
    change A=A.image (g.chart.inverse.f ∘ (h.chart.f ∘ g.chart.f))
    rw [← image_image,← image_image,← e,image_image]
    simp [Function.comp_def,g.chart.undo]
  have a := u v y
  rw [← t] at a
  change g.chart.inverse.f (h.chart.f (g.chart.f p))=p at a
  have z := congrArg g.chart.f a
  rw [g.chart.redo,g.action,h.action] at z
  exact z

theorem HasPoint.move (u : HasPoint A) (h : Congruent A B) : HasPoint B := by
  obtain ⟨p,y⟩ := u
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp h
  exact ⟨_,y.move g⟩

theorem edge_not_fixed (u : IsHalfTurn g) (y : Adj p (g.map p)) (x : Pt) : g.map x≠x := by
  obtain ⟨i,n⟩ := y
  intro v
  rw [u.point] at n v
  have d : ∀ j : I, (dir j).1%2=1 ∨ (dir j).2%2=1 := by decide +kernel
  have := d i
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at n v
  omega

theorem half_point (u : IsHalfTurn g) (w : A=A.image g.map) (a : Flat A) :
    HasPoint A ↔ A.card%2=1 := by
  constructor
  · rintro ⟨p,y⟩
    by_contra! m
    obtain ⟨v,_,_,n⟩ := (u.contact_iff w a).mpr (by omega)
    exact edge_not_fixed u n p (y g w)
  intro h
  obtain ⟨x,_,v⟩ := (u.cell_iff w).mpr h
  have z := g.bary A x
  rw [← w,v] at z
  have y : baryVector A x=0 := by
    generalize baryVector A x=t at z ⊢
    change t=g.map t-g.map 0 at z
    rw [u.point,u.point] at z
    simp [Prod.ext_iff] at z ⊢
    omega
  exact ⟨x,fun _ => bary_fixed (card_pos.mpr a.non) y⟩

end PointGroup

end Hex.Honey
