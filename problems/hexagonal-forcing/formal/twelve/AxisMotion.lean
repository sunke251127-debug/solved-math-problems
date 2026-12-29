import MirrorAxis

/-! Two perpendicular mirrors from a half-turn and any reflection. The point of intersection need not be a cell center. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def IsHalfTurn (g : Pose) := g.mirror=false ∧ g.turn=3

def Twofold (A : Finset Pt) := ∃ g : Pose, IsHalfTurn g ∧ A=A.image g.map

def TwoAxes (A : Finset Pt) := Twofold A ∧ ParityMotion true A A

theorem IsHalfTurn.point (m : IsHalfTurn g) (x) : g.map x=g.center-x := by
  simp [Pose.map,m.1,m.2,Chart.rot,Prod.ext_iff]
  omega

theorem IsHalfTurn.twice (m : IsHalfTurn g) : Function.Involutive g.chart.f := by
  intro x
  rw [funext g.action,m.point,m.point,sub_sub_cancel]

theorem IsHalfTurn.switch (m : IsHalfTurn g) : (!tint g.turn)=true := by rw [m.2]; rfl

theorem bary_injective (l : 0<A.card) : Function.Injective (baryVector A) := by
  intro x y e
  have h := sub_left_inj.mp (show A.card • x-∑ q ∈ A,q=A.card • y-∑ q ∈ A,q from e)
  have f {p q : ℤ} (u : A.card • p=A.card • q) : p=q := by
    rw [nsmul_eq_mul,nsmul_eq_mul] at u
    exact mul_left_cancel₀ (by omega : (A.card:ℤ)≠0) u
  exact Prod.ext (f (congrArg Prod.fst h)) (f (congrArg Prod.snd h))

theorem Pose.mirror_square (m : h.mirror=true) (l : 0<A.card) (e : A=A.image h.map) :
    Function.Involutive h.chart.f := by
  have u : Function.Involutive h.linearPart := by
    intro x
    have r : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    change h.map (h.map x-h.map 0)-h.map 0=x
    rcases r h.turn with b|b|b|b|b|b <;>
      simp [Pose.map,m,b,Chart.rot,Prod.ext_iff]
  intro x
  rw [funext h.action]
  apply bary_injective l
  have t (y) : baryVector A (h.map y)=h.linearPart (baryVector A y) :=
    by have a := h.bary A y;rw [← e] at a; exact a
  rw [t,t,u _]

theorem IsHalfTurn.other (r : IsHalfTurn g) (m : h.mirror=true) :
    ∃ z : Pose, z.mirror=true ∧ z.map=g.map ∘ h.map ∧
      (!tint z.turn)=tint h.turn := by
  let z : Pose := ⟨g.center-h.center,h.turn+3,true⟩
  refine ⟨z,rfl,?_,(by decide : ∀ i : I, (!tint (i+3))=tint i) _⟩
  funext p
  rw [Function.comp_apply,r.point]
  have d : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases d h.turn with b|b|b|b|b|b <;>
    simp [z,Pose.map,m,b,Chart.rot,Prod.ext_iff] <;> omega

end Hex.Honey
