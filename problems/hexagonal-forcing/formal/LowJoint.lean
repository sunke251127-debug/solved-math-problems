import Match6
import SoloLow
import MultiMass
import JointNumber

/-! Reduction of the entire order-six minimum, including the
distribution of the forcing numbers, to the lone-core theorem. -/
set_option autoImplicit false
namespace Hex.Honey
open Finset Grow Frontier
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
variable {A : Finset Pt}

theorem World.joint_six_solo (D : World) (a : JointOptimal D.A 6) :
    Fintype.card D.Area=1 := by
  by_contra e
  have h := D.multi_mass a.1 e
  have t := a.2.trans_le J6_upper
  omega

theorem six_light (s : SingleSix) (x : Optimal A 6) (h : (maxima A).card<704) :
    Within (stock bank6) A := by
  obtain ⟨M,m⟩ := x.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr x.1,m⟩
  exact s D x (by by_contra t;exact h.not_ge (D.multi_mass x t))

theorem J_six_of (s : SingleSix) : J 6=512 := by
  obtain ⟨A,x,h⟩ := J_spec (k:=6) (by decide)
  have l := h.trans_le J6_upper
  have u := solo_mass (six_light s x (by omega))
  rcases u with ⟨m,_⟩|m <;> omega

theorem joint6_iff_of (s : SingleSix) :
    JointOptimal A 6 ↔ Within (stock (slice bank6 512)) A := by
  rw [bank6_ok.at_mass,JointOptimal,J_six_of s]
  exact ⟨fun ⟨a,h⟩ => ⟨six_light s a (by omega),h⟩,
    fun ⟨u,h⟩ => ⟨(bank6_ok.matching u).1,h⟩⟩

theorem Grow.joint_six_of (s : SingleSix) :
    JointCatalogue (stock (slice bank6 512)) 6 11 :=
  first_six.joint_of_iff (fun _ => joint6_iff_of s)

theorem joint_six_bins_of (s : SingleSix) (a : JointOptimal A 6) :
    ∀ j, frequency A j=Poly.atD lowSix j := by
  have v := bank6_ok.at_mass.mp ((joint6_iff_of s).mp a)
  exact ((solo_mass v.1).resolve_right (by have := v.2;omega)).2

theorem T_six_of (s : SingleSix) : T 6=1 := by
  apply T_single (by decide)
  intro A B a b
  exact funext fun j => (joint_six_bins_of s a j).trans (joint_six_bins_of s b j).symm

end Hex.Honey
