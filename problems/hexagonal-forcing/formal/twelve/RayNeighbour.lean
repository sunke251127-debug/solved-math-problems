import RaySeats0
import RaySeats1
import RaySeats2
import RaySeats3
import RaySeats4
import RaySeats5
import RayWings

/-! A zero-cost neighbour has one of the listed arms. Only the selected contact needs marking. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem ray_neighbour (hk : 3≤k) (a : Optimal D.A k)
    (b : D.StandardHub j ∨ D.StandardSix j) (w : t ∈ D.split.neighbors j) :
    D.BranchList j t branchRay := by
  have h := D.optimal_compact hk a j
  rcases b with b|b
  · obtain ⟨u,m,e⟩ := D.joint_colours hk a b.1 (!D.hue t.val)
    have n : D.hue t.val ≠ D.hue u.val := by rw [e];cases D.hue t.val <;> decide
    obtain ⟨_,c,F,_,r,_,_⟩ := D.hub_form hk a b.1 w (D.at_joint.mp m).1 n
    exact D.roster_branch h r.symm roster0 rayPoses0 w
  obtain ⟨B,m,c,F,r⟩ := match_six h b.1 b.2.1
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl)|rfl
  · exact D.roster_branch h r.symm roster1 rayPoses1 w
  · exact D.roster_branch h r.symm roster2 rayPoses2 w
  · exact D.roster_branch h r.symm roster3 rayPoses3 w
  · exact D.roster_branch h r.symm roster4 rayPoses4 w
  exact D.roster_branch h r.symm roster5 rayPoses5 w

theorem ray_wing {c : Bool} {F : Chart c} {s : Seat}
    (hk : 3≤k) (a : Optimal D.A k) (b : D.StandardHub j ∨ D.StandardSix j)
    (n : j≠i) (m : t ∈ D.split.neighbors i) (w : t ∈ D.split.neighbors j)
    (count : D.numRegion t=2) (v : D.Display i t F s) :
    ∃ Z ∈ addRay, D.wing i j t=(turned s Z).toFinset.image F.f := by
  have h := D.trim_optimal hk a t
  obtain ⟨G,r,e⟩ := D.show_dock (h.small i) m v
  obtain ⟨Z,u,f⟩ := D.wing_placed h count n w r
    (D.ray_neighbour hk a b w) addRay_checked
  exact ⟨Z,u,by rw [f,e,turned,map_list,image_image]⟩

end Hex.Honey.World
