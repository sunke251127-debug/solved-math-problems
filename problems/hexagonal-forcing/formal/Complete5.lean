import ForkTree
import Fork5B
import Fork5C
import TenCoverage
import BankResults

/-! Completeness at forcing number five. -/
namespace Hex.Honey.Grow
open Finset

theorem cover5 (A : Finset Pt) (a : Optimal A 5) : Within (stock bank5) A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  rcases D.five_profiles a with p|p|p
  · obtain ⟨L,w,g⟩ := single_five D a p
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp w
    exact ⟨_,List.mem_map_of_mem (List.mem_of_mem_take h),g⟩
  · exact D.pair_five a p
  refine D.fork_covered (by decide) a p (by decide)
    (fun _ _ _ q => D.two_leaf (by decide) a q) ?_ add2_checked side2A_pass ?_
  · intro i q
    rw [(D.clip_counts (by decide) a i).1 q,formula]
    decide
  rintro s (rfl|rfl)
  · exact ⟨_,side6B_pass,Fork5Bpass⟩
  exact ⟨_,side6C_pass,Fork5Cpass⟩

theorem complete5 :
    Catalogue (stock bank5) 5 232 ∧ J 5=256 ∧ JointCatalogue (stock (slice bank5 256)) 5 4 :=
  complete5_of cover5

end Hex.Honey.Grow