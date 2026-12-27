import PairTree
import HubSelect
import Tails2

/-! Coverage for a marked three-region tree follows from two finite
tests, one for each relative placement of the second post. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

open Grow
variable {r : D.Area} {u : D.Gate}

theorem whole_fork (hk : 3 ≤ k) (a : Optimal D.A k)
    (m : j ∈ D.hubs) (x : D.JoinAt j i t) (y : D.JoinAt j r u)
    (q : (D.figures r).q=6) (n : t ≠ u) (s : 13+(D.clip i).card+22=H k) :
    D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u := by
  have ht := D.trim_optimal hk a t
  have hu := D.trim_optimal hk a u
  obtain ⟨sx,ex⟩ := D.wing_size ht x.count x.near x.parent
  obtain ⟨sy,ey⟩ := D.wing_size hu y.count y.near y.parent
  have b := (D.clip_counts hk a j).2.1 m
  have w := (D.clip_counts hk a r).2.2.2 q
  have h := (D.wings_apart j x.own y.own n).disj
  have d := D.wing_disjoint x.sep x.near x.parent
  have e := D.wing_disjoint y.sep y.near y.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (D.clip_card (ht.small j)).1 sx) sy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨e,h⟩),
    card_union_of_disjoint d,ex,ey,b,w,s,a.2.2.2]

theorem fork_covered {T B W S : Stock} {q : ℕ} (hk : 3 ≤ k) (a : Optimal D.A k)
    (f : D.ForkType q) (d : q ≠ 4)
    (leaf : ∀ (i : D.Area) (t : D.Gate), D.joint i={t} → (D.figures i).q=q →
      D.BranchList i t B)
    (size : ∀ (i : D.Area), (D.figures i).q=q → 13+(D.clip i).card+22=H k)
    (list : TailList B W) (v : PostTest postA W S)
    (b : ∀ p, p=postB ∨ p=postC → ∃ V, PostTest p add6 V ∧ FitMatrix T hubCells S V) :
    Within T D.A := by
  obtain ⟨C,j,i,r,m,yi,yr,e⟩ := f
  have g := (D.atHub.mp m).1
  obtain ⟨t,u,x,y,o⟩ := D.fork_tree hk a C m
    (show i ≠ j by rintro rfl;omega) (show r ≠ j by rintro rfl;omega) e
  have h : t ≠ u := by rintro rfl;exact o rfl
  obtain ⟨p,c,F,ch,l,w,z⟩ := D.hub_form hk a m x.parent y.parent o
  obtain ⟨V,pv,tests⟩ := b p ch
  have left := D.wing_filtered (D.trim_optimal hk a t) x l w (leaf i t x.own yi) list v
  have right := D.wing_filtered (D.trim_optimal hk a u) y l z
    (six_leaf D hk a y.own yr) add6_checked pv
  exact joint_fit F tests l left right (D.wings_apart j x.own y.own h)
    (D.whole_fork hk a m x y yr h (size i yi))
end Hex.Honey.World