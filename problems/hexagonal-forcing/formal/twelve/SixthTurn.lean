import ThirdCycle
import Valence

/-! A rotation by one step around a cell forces a full
three-hexagon corner in every nontrivial invariant connected patch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def Sixth (g : Pose) := g.mirror=false ∧ (g.turn=1 ∨ g.turn=5)

def Pose.afterSpin (g h : Pose) : Pose := ⟨g.map h.center,g.turn+h.turn,false⟩

theorem Pose.spin_map (a : g.mirror=false) (b : h.mirror=false) :
    (g.afterSpin h).map=g.map ∘ h.map := by
  let u := g.afterSpin h
  have d (x) : u.chart.d x=(g.chart.comp h.chart).d x := by
    change u.chart.d x=g.chart.d (h.chart.d x)
    rw [direction,direction,direction]
    simp [u,afterSpin,bearing,a,b]
    exact (by decide : ∀ i j k : I, i+j+k=i+(j+k)) _ _ _
  have z : u.chart.f 0=(g.chart.comp h.chart).f 0 := by
    change u.chart.f 0=g.chart.f (h.chart.f 0)
    rw [home_point,home_point,action]
    rfl
  change u.map=_
  ext p : 1
  rw [← action,u.chart.same_map _ z (d 0) (d 1)]
  change g.chart.f (h.chart.f p)=g.map (h.map p)
  rw [action,action]

theorem Pose.spin_keep (a : g.mirror=false) (b : h.mirror=false)
    (p : A=A.image g.map) (q : A=A.image h.map) :
    A=A.image (g.afterSpin h).map := by
  rw [spin_map a b,← image_image,← q,← p]

theorem Sixth.triangular (w : Sixth g) : Triangular (g.afterSpin g) := by
  refine ⟨rfl,?_⟩
  change g.turn+g.turn=2 ∨ g.turn+g.turn=4
  rcases w.2 with q|q <;> rw [q] <;> decide

theorem Sixth.buried_cell {x : Pt} (w : Sixth g) (fix : g.map x=x)
    (m : x ∈ A) (l : Meets A) (r : 1<A.card) (s : ∀ y ∈ A, g.map y ∈ A) :
    (buried A).Nonempty := by
  have near : ∃ i : I, x+dir i ∈ A := by
    by_contra! bad
    have t : A ⊆ ({x} : Finset Pt) := by
      intro y n
      apply mem_singleton.mpr
      refine l (fun a => a=x) ?_ x m rfl y n
      rintro a _ b v ⟨i,rfl⟩ rfl
      exact (bad i v).elim
    have := card_le_card t
    rw [card_singleton] at this
    omega
  obtain ⟨i,q⟩ := near
  have d := s _ q
  rw [← g.action,← g.chart.move,g.action,fix,g.direction] at d
  rcases w with ⟨a,r|r⟩
  · rw [Pose.bearing,a,r] at d
    refine ⟨_,in_buried.mpr ((star_full m i).mpr ⟨q,?_⟩)⟩
    rw [(by decide : ∀ j : I, j+1=1+j) i]
    exact d
  have p : Pose.bearing g.mirror g.turn i=i-1 := by
    rw [a,r]
    exact (by decide : ∀ j : I, Pose.bearing false 5 j=j-1) _
  rw [p] at d
  exact ⟨_,in_buried.mpr ((star_full m (i-1)).mpr ⟨d,by rw [(by decide : ∀ j : I, j-1+1=j) i];exact q⟩)⟩

end Hex.Honey
