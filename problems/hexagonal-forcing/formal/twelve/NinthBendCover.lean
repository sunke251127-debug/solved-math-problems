import NinthCore
import NinthReach
import ReviewV
import SpursV
import ReviewW
import SpursW
import Review5
import TwoLeaf

/-! Coverage of the three profiles with a long side. The asymmetric
pair of rates occurs exactly in the five-terminal centre case here. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem six_long (a : Optimal D.A 9) (z : D.Binary) (x : D.BentNine j t 6) :
    D.FaceSide j t addW x.path.cells :=
  x.branch_side a z (six_leaf D (by decide) a x.edge.own x.leaf) add6_checked spurW addW_checked

theorem five_regions {Z : Stock} (a : Optimal D.A 9) (z : D.Binary) (d : D.LongNine j)
    (sb : OnStock (Leads addV addW Z 3 0) Grow.matchList) : Within Z D.A := by
  obtain ⟨s,t,u,ne,⟨x⟩,⟨y⟩⟩ := d
  have l := x.branch_side a z (D.two_leaf (by decide) a x.leaf) add2_checked spurV addV_checked
  exact by_chart a (D.full_six s x.link y.link ne)
    (x.two_paths y a z ne s.1 rfl l (D.six_long a z y))
    (match_six (D.optimal_compact (by decide) a j) s.1 s.2.1) sb

theorem four_regions {Z : Stock} (a : Optimal D.A 9) (z : D.Binary) (d : D.MixedNine j)
    (fs : OnStock (Leads add6 addW Z 2 1) grid5)
    (sf : OnStock (Leads add5 addW Z 3 0) Grow.matchList) : Within Z D.A := by
  obtain ⟨i,t,u,x,ne,⟨y⟩,g⟩ := d
  have b := D.six_long a z y
  have h := D.clip_counts (by decide) a
  rcases g with ⟨q,p,k,f⟩|⟨s,q⟩
  · have sz : (D.clip j).card+(D.clip i).card+(13+(D.clip y.tip).card)=H 9 := by
      rw [(h _).2.2.1 q,(h _).2.2.2 f.1,(h _).2.2.2 y.leaf,formula]
      decide
    have w : D.Rates j t u 2 1 := ⟨by omega,x.joint,y.link,ne,fun _ => k,by simp⟩
    exact by_chart a w (y.reached a z x ne (D.bare_six a x f.1) b sz) (D.five_centre a q) fs
  have sz : (D.clip j).card+(D.clip i).card+(13+(D.clip y.tip).card)=H 9 := by
    rw [(h _).2.2.2 s.1,(h _).2.2.1 q,(h _).2.2.2 y.leaf,formula]
    decide
  have d := D.leaf_side (D.trim_optimal (by decide) a t) x
    (five_leaf D (by decide) a x.own q) add5_checked
  exact by_chart a (D.full_six s x.joint y.link ne) (y.reached a z x ne d b sz)
    (match_six (D.optimal_compact (by decide) a j) s.1 s.2.1) sf

end Hex.Honey.World
