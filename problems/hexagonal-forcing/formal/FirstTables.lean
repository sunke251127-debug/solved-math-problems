import Coverage2
import Inertia

/-! Unconditional classification for one and two forcing vertices. -/
namespace Hex.Honey.Grow
open Finset

def bests1 : Stock := [[(0,0)]]

theorem catalogue1 : Catalogue bests1 1 1 := by
  apply one_model (by decide) rfl
  intro A h
  have a : A.card=1 := h.2.2.2.trans main_result.1
  obtain ⟨p,rfl⟩ := card_eq_one.mp a
  refine ⟨[(0,0)],by simp [bests1],Congruent.pose_iff.mpr ⟨⟨p,0,false⟩,?_⟩⟩
  simp [Pose.map,Chart.rot]

theorem catalogue2 : Catalogue bests2 2 1 := one_model (by decide) rfl coverage2

set_option maxHeartbeats 4000000 in
theorem distinct3 : (bests3.map mark2).Nodup := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem distinct4 : (bests4.map mark2).Nodup := by decide +kernel

end Hex.Honey.Grow
