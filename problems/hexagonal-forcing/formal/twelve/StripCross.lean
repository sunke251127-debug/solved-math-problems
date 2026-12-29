import StripAxis

/-! At a two-port centre the four neighbours specified by the unique dock body cannot lie in the six-seed strip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
variable {i : D.Area}

theorem strip_two (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures i).q=2)
    (u : Band D.A BoxBase6.cells) (v : ∃ p ∈ i.val, p.1=2) : False := by
  obtain ⟨t,w,_⟩ := D.port_each true i
  have h := D.optimal_compact hk a i
  obtain ⟨F,g⟩ := D.dock_exists h w
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  have x : i.val={F.f 0} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show F.f 0 ∈ i.val from g.pos))
    (by rw [card_singleton];omega)).symm
  obtain ⟨L,m,y⟩ := D.two_leaf (t:=t) hk a q F g
  have : L=twig := by simpa [branch2] using m
  subst L
  have b : ∀ s ∈ baseCross, F.f s ∈ D.A := by
    intro s j
    simp only [baseCross,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|j
    · exact D.room_sub _ g.left
    · exact D.room_sub _ g.right
    have f : s ∈ twig := by rcases j with rfl|rfl <;> decide +kernel
    have l : F.f s ∈ D.branchBody i t :=
      y.symm ▸ mem_image_of_mem F.f (List.mem_toFinset.mpr f)
    exact inside_clip i (mem_sdiff.mp l).1
  have p : F.f 0 ∈ D.A := D.area_sub i g.pos
  obtain ⟨r,n,r'⟩ := v
  rw [x,mem_singleton] at n
  rw [n] at r'
  obtain ⟨d,h⟩ := F.poses
  rw [h] at b r' p
  exact cross_strip u p r' b

end Ternary

end Hex.Honey
