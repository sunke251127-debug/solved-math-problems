import RegionRows
import WingMove

/-! The normalized local states are in bijection with maximum independent
sets of the clipped region itself. No global optimality is needed for
the equality, only compactness of the region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i : D.Area} {t : D.Gate}
set_option maxHeartbeats 1000000

theorem clip_mass (h : (D.sector i).Compact) :
    (D.rows i).card=(maxima (D.clip i)).card := by
  choose! X a p using fun f (v : f ∈ D.rows i) => (D.rows_iff h).mpr (D.in_rows.mp v).1
  have e : (D.rows i).image X=maxima (D.clip i) := by
    ext Y
    rw [mem_image,in_maxima]
    constructor
    · rintro ⟨f,m,rfl⟩
      exact a f m
    intro m
    obtain ⟨g,l,u⟩ := D.read_clip h m
    let f := fun b => if b ∈ D.sites i then g b else false
    have w (b) (r : b ∈ D.sites i) : f b=g b := if_pos r
    have z : f ∈ D.rows i := by
      refine D.in_rows.mpr ⟨?_,fun _ r => if_neg r⟩
      intro x j y k
      rw [w _ j,w _ k]
      exact l x y
    refine ⟨f,z,?_⟩
    ext v
    by_cases c : v ∈ verts (D.clip i)
    · rw [← truth_mem,← truth_mem,p f z _ c,w _ (D.clip_label c),← u v c]
    exact iff_of_false (fun b => c ((independent_touch.mp (a f z).1).1 b))
      (fun b => c ((independent_touch.mp m.1).1 b))
  rw [← e,card_image_of_injOn]
  intro f v g u d
  refine D.agree_rows v u (fun b r => ?_)
  obtain ⟨x,n,rfl⟩ := D.atSite.mp r
  have m : x ∈ verts (D.clip i) := verts_mono subset_union_left n
  rw [← p f v _ m,← p g u _ m,d]

theorem branch_clip {S : Stock} (h : (D.sector i).Compact) (n : t ∈ D.split.neighbors i)
    (s : D.BranchList i t S) : ∃ B ∈ S, Congruent (B++basePair).toFinset (D.clip i) := by
  obtain ⟨F,r⟩ := D.dock_exists h n
  obtain ⟨B,z,w⟩ := s F r
  refine ⟨B,z,_,F,?_⟩
  rw [List.toFinset_append,image_union,← w,← D.front_pair h r,D.body_cap n]

end Hex.Honey.World
