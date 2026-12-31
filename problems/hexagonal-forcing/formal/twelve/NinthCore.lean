import NinthRoute
import NinthFive
import MatchedCharts
import GridRun5
import GridRun8
import EightLeaf
import LeafCoverage
import ShortFork
import HubShapes

/-! Only three non-hub centre shelves occur at order nine. The
four-terminal centre has two possible second sockets. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem five_centre (a : Optimal D.A 9) (q : (D.figures j).q=5) :
    Within grid5 (D.clip j) := by
  have h := D.region_list (by decide) a.2.2.1 a.2.2.2 j
  unfold Region.listed at h
  exact D.matched_loose (by decide) a q (by omega) (by decide) loose3 gridRun5

theorem eight_centre (a : Optimal D.A 9) (q : (D.figures j).q=8) (d : (D.figures j).D=0) :
    Within grid8 (D.clip j) := by
  have h := D.region_list (by decide) a.2.2.1 a.2.2.2 j
  unfold Region.listed at h
  have g := D.optimal_compact (by decide) a j
  have z : (D.sector j).core.card=(D.figures j).z := (D.sector j).bare_card g
  exact D.matched_rim g (by omega) q d level7 gridRun8

theorem four_centre {S T Z : Stock} (a : Optimal D.A 9)
    (p : t ∈ D.joint j) (q : u ∈ D.joint j) (ne : t≠u)
    (c : (D.figures j).q=4) (g : D.gap j=0) (h : D.TwoSides j t u S T)
    (v : ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s S T) :
    Within Z D.A := by
  have b : D.fee j=0 := by have := D.fee_cast (by decide) a j;omega
  have f := (D.standard_away (by decide) a b).resolve_right
    (fun y => by have := y.1;omega)
  have z := D.separated (by decide : 2≤9) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨w,o,e⟩ := D.standard_pair z f p
  have m := (mem_insert.mp (e ▸ q : u ∈ ({t,w} : Finset D.Gate))).resolve_left ne.symm
  obtain rfl := mem_singleton.mp m
  obtain ⟨s,_,_,m,l,y,x⟩ := D.hub_form (by decide) a f.1 (D.at_joint.mp p).1 (D.at_joint.mp q).1 o
  exact h.locate l y x (v _ m)

theorem full_six (c : D.StandardSix j) (p : t ∈ D.joint j) (q : u ∈ D.joint j)
    (ne : t≠u) : D.Rates j t u 3 0 := by
  refine ⟨?_,p,q,ne,by simp,by simp⟩
  rw [target,sum_congr rfl (c.2.2 true).2,sum_const,(c.2.2 true).1]
  decide

theorem double_zero {n : ℕ} (x : t ∈ D.zeroPorts j) (y : u ∈ D.zeroPorts j)
    (ne : t≠u) (b : (n:ℤ) ≤ D.target j) : D.Rates j t u n 2 :=
  ⟨b,(mem_filter.mp x).1,(mem_filter.mp y).1,ne,fun _ => x,fun _ => y⟩

theorem bare_six (a : Optimal D.A 9) (x : D.JoinAt j i t) (w : (D.figures i).q=6) :
    D.FaceSide j t add6 (D.wing j i t) :=
  D.leaf_side (D.trim_optimal (by decide) a t) x (six_leaf D (by decide) a x.own w) add6_checked

theorem bare_eight (a : Optimal D.A 9) (x : D.JoinAt j i t) (w : (D.figures i).q=8)
    (d : (D.figures i).D=0) (p : 2*D.gap i+6=(D.figures i).q) :
    D.FaceSide j t addP8 (D.wing j i t) :=
  D.leaf_side (D.trim_optimal (by decide) a t) x
    (D.eight_leaf (by decide) a (by omega) w d (by simp [x.own])) addP8_checked

end Hex.Honey.World
