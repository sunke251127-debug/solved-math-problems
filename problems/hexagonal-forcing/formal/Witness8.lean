import Bank8Data
import JointExtra

/-! Only the mass test and a single histogram are needed here. -/
namespace Hex.Honey.Grow
open Finset Frontier

def joint_poly8 : Poly :=
  [0,0,0,0,0,0,0,0,1072,5408,12232,15760,12168,5536,1400,176,8]

theorem histogram8 : ∀ r ∈ bank8, r.poly=joint_poly8 := by decide +kernel

def exemplar8 (i : Fin bank8.length) := (bank8.get i).cells.toFinset

theorem valid_joint8 (v : Witnesses bank8 8 80) (i : Fin bank8.length) :
    JointOptimal (exemplar8 i) 8 ∧ ∀ j, frequency (exemplar8 i) j=Poly.atD joint_poly8 j := by
  obtain ⟨o,_,u⟩ := v.each _ (List.get_mem _ i)
  have h := histogram8 _ (List.get_mem _ i)
  rw [h] at u
  exact ⟨⟨o,u.count.trans ((show Poly.total joint_poly8=53760 by decide).trans
    J_extra_values.1.symm)⟩,u.bins⟩

end Hex.Honey.Grow
