import ForkTree
import Fork7B
import Fork7C
import BankResults

/-! Completeness at forcing number seven. -/
namespace Hex.Honey.Grow
open Finset

theorem cover7 (A : Finset Pt) (a : Optimal A 7) : Within (stock bank7) A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  refine D.fork_covered (by decide) a (D.seven_profile a) (by decide)
    (fun _ _ w q => six_leaf D (by decide) a w q) ?_ add6_checked side6A_pass ?_
  · intro i q
    rw [(D.clip_counts (by decide) a i).2.2.2 q,formula]
    decide
  rintro s (rfl|rfl)
  · exact ⟨_,side6B_pass,Fork7Bpass⟩
  exact ⟨_,side6C_pass,Fork7Cpass⟩

theorem complete7 :
    Catalogue (stock bank7) 7 167 ∧ J 7=26880 ∧ JointCatalogue (stock (slice bank7 26880)) 7 17 :=
  complete7_of cover7

end Hex.Honey.Grow