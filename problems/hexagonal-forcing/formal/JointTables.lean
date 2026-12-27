import SmallResult

/-! All simultaneous minimizers in the first four sizes. -/
namespace Hex.Honey.Grow
open Finset Frontier

def jointBests2 : Stock := [best2_0]

theorem double2 : J 2=12 ∧ JointCatalogue jointBests2 2 1 := by
  apply joint_of (by decide) catalogue2 _ _ rfl (by decide)
  · simp [jointBests2]
  · intro L h
    simp only [bests2,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · rw [best2_0_checked.count]
      exact ⟨by decide,fun _ => List.mem_of_getElem? (show jointBests2[0]?=some best2_0 from rfl)⟩
  · intro L h
    simp only [jointBests2,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact ⟨catalogue2.2.1 _ (List.mem_of_getElem? (show bests2[0]?=some best2_0 from rfl)),best2_0_checked.count⟩

def jointBests3 : Stock := [best3_2]

theorem double3 : J 3=44 ∧ JointCatalogue jointBests3 3 1 := by
  apply joint_of (by decide) catalogue3 _ _ rfl (by decide)
  · simp [jointBests3]
  · intro L h
    simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [best3_0_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best3_1_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best3_2_checked.count]
      exact ⟨by decide,fun _ => List.mem_of_getElem? (show jointBests3[0]?=some best3_2 from rfl)⟩
    · rw [best3_3_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
  · intro L h
    simp only [jointBests3,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact ⟨catalogue3.2.1 _ (List.mem_of_getElem? (show bests3[2]?=some best3_2 from rfl)),best3_2_checked.count⟩

def jointBests4 : Stock := [best4_0,best4_2,best4_3]

set_option maxHeartbeats 6000000 in
theorem double4 : J 4=128 ∧ JointCatalogue jointBests4 4 3 := by
  apply joint_of (by decide) catalogue4 _ _ rfl (by decide)
  · decide +kernel
  · intro L h
    simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [best4_0_checked.count]
      exact ⟨by decide,fun _ => List.mem_of_getElem? (show jointBests4[0]?=some best4_0 from rfl)⟩
    · rw [best4_1_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best4_2_checked.count]
      exact ⟨by decide,fun _ => List.mem_of_getElem? (show jointBests4[1]?=some best4_2 from rfl)⟩
    · rw [best4_3_checked.count]
      exact ⟨by decide,fun _ => List.mem_of_getElem? (show jointBests4[2]?=some best4_3 from rfl)⟩
    · rw [best4_4_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best4_5_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best4_6_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
    · rw [best4_7_checked.count]
      exact ⟨by decide,by intro a;exfalso;revert a;decide +kernel⟩
  · intro L h
    simp only [jointBests4,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨catalogue4.2.1 _ (List.mem_of_getElem? (show bests4[0]?=some best4_0 from rfl)),best4_0_checked.count⟩
    · exact ⟨catalogue4.2.1 _ (List.mem_of_getElem? (show bests4[2]?=some best4_2 from rfl)),best4_2_checked.count⟩
    · exact ⟨catalogue4.2.1 _ (List.mem_of_getElem? (show bests4[3]?=some best4_3 from rfl)),best4_3_checked.count⟩

theorem first_J : J 1=2 ∧ J 2=12 ∧ J 3=44 ∧ J 4=128 :=
  ⟨J_one,double2.1,double3.1,double4.1⟩

theorem all_joint : JointCatalogue bests1 1 1 ∧ JointCatalogue jointBests2 2 1 ∧
    JointCatalogue jointBests3 3 1 ∧ JointCatalogue jointBests4 4 3 :=
  ⟨joint1,double2.2,double3.2,double4.2⟩

end Hex.Honey.Grow
