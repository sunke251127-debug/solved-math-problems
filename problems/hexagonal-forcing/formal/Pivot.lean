import Arm
import SidesOrder
namespace Hex.Honey.World.Arm
open Finset
open scoped Classical
variable {D : World} {w : D.Area} {p : Pt} {g : I}
variable (L : D.Arm w p g)
include L

theorem forced : D.selectedEdge (side (leafL p g) (g+3)) := by
  rw [← step23]
  apply D.force_right L.liveL (g+2)
  · have n : D.lab (extra p g) ≠ D.lab (corner (leafL p g) (g+1)) := by
      rw [L.left_mark.2.1]
      exact L.left_mark.2.2.2
    apply D.unmatched n (sideA ..)
    rw [← step12]
    exact sideB ..
  · have n : D.lab (extra p g) ≠ D.lab (corner (leafR p g) (g+1)) := by
      rw [L.right_mark.1]
      exact L.right_mark.2.2.2
    apply D.unmatched n
    · exact fork_hits (by simp [fork])
    · rw [extra_third];exact sideA ..

theorem together : D.lab (extra p g)=D.lab (anchor p g) := by
  have h := L.forced
  rw [← step23] at h
  have z := D.matched_next h
  rwa [step23,back_l] at z

theorem forced_side : D.selectedEdge (side p (g+3)) := by
  rw [← step23]
  apply D.force_right L.live (g+2)
  · intro a
    have b : net.hit (anchor p g) (side p (g+2)) := by
      rw [← step12]
      exact sideB ..
    have e := L.forced
    have h : net.hit (anchor p g) (side (leafL p g) (g+3)) := by
      rw [← back_l]
      exact sideA ..
    have ne := third_off p (g+1)
    rw [third,(show ∀ i : I, i+1+2=i+3 by decide +kernel)] at ne
    exact ne ((D.chosen_unique a e b h) ▸ has_side p (g+2))
  · have n : D.lab (corner p (g+2)) ≠ D.lab (corner (leafR p g) (g+3)) := by
      rw [L.right_mark.2.2.1]
      exact fun eq => (D.atMiddle.mp (L.center_mid _)).2 (eq.symm ▸ L.b.property)
    apply D.unmatched n
    · exact fork_hits (by simp [fork])
    · rw [wing_third,← step34]
      exact sideB ..

theorem across : D.lab (corner p (g+2))=D.lab (corner p (g+3)) := by
  rw [← step23]
  apply D.matched_next
  rw [step23]
  exact L.forced_side

theorem to_pivot (s : D.Separated) {y} (m : y ∈ D.ports (low g) w) :
    D.view (low g) y (D.lab (anchor p g)) := by
  rw [← L.together]
  rcases L.all_ports s m with rfl|rfl
  · have e := D.next_arc L.liveL (diff_tint g)
    rw [step12,L.left_mark.2.1] at e
    exact e
  · have e := D.prev_arc L.liveR (diff_tint g)
    rw [L.right_mark.1,(show ∀ i : I, i+1-1=i by decide +kernel),extra_r] at e
    exact e

theorem left_arc :
    D.view (low g) (D.lab (anchor p g)) (D.lab (corner p g)) := by
  have h := D.prev_arc L.live (diff_tint g)
  rwa [(show ∀ i : I, i+1-1=i by decide +kernel)] at h

theorem right_arc :
    D.view (low g) (D.lab (anchor p g)) (D.lab (corner p (g+2))) := by
  have h := D.next_arc L.live (diff_tint g)
  rwa [step12] at h
end Hex.Honey.World.Arm
