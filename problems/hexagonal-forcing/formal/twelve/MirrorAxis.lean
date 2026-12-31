import SixthExclude
import HigherMoment

/-! The center of a threefold invariant patch is intrinsic. A mirror must fix it. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {x : Pt}

theorem Triangular.bary_zero (u : Triangular g) (a : A=A.image g.map)
    (m : g.map x=x) : baryVector A x=0 := by
  have e := g.bary A x
  rw [← a,m] at e
  generalize baryVector A x=y at e ⊢
  change y=g.map y-g.map 0 at e
  obtain ⟨v,b|b⟩ := u <;>
    simp [Pose.map,v,b,Chart.rot,Prod.ext_iff] at e ⊢ <;> omega

theorem bary_fixed (u : 0<A.card) (m : baryVector A x=0)
    (a : A=A.image g.map) : g.map x=x := by
  have w := g.bary A x
  rw [← a,m,map_zero] at w
  have r := (sub_eq_zero.mp w).trans (sub_eq_zero.mp m).symm
  have l {p q : ℤ} (e : A.card • p=A.card • q) : p=q := by
    rw [nsmul_eq_mul,nsmul_eq_mul] at e
    exact mul_left_cancel₀ (by omega : (A.card:ℤ)≠0) e
  exact Prod.ext (l (congrArg Prod.fst r)) (l (congrArg Prod.snd r))

theorem Pose.involutive_mirror (c : g.mirror=true) (m : g.map x=x) :
    Function.Involutive g.map := by
  intro y
  have a : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases a g.turn with b|b|b|b|b|b <;>
    simp [Pose.map,c,b,Chart.rot,Prod.ext_iff] at m ⊢ <;> omega

theorem Pose.involutive_chart (c : g.mirror=true) (m : g.map x=x) :
    Function.Involutive g.chart.f := by
  rw [funext g.action]
  exact involutive_mirror c m

end Hex.Honey
