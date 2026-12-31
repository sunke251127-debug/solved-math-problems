import FarPair
import FarFrame

/-! Record the centre and the two unequally sized arms of a path. The Boolean distinguishes an exceptional leaf from an exceptional penultimate tile. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

def pathKind (e : Bool) : Kind12 := if e then .end8 else .path6

def FarLeg.PriceCase {D : World} {j : D.Area} {t : D.Gate} (x : D.FarLeg j t) : Bool → Prop
  | false => D.target x.hub=2 ∧ (D.figures x.hub).q=6 ∧ (D.figures x.hub).D=0 ∧
    t ∈ D.zeroPorts x.hub ∧ x.post ∈ D.zeroPorts x.hub ∧ D.StandardSix x.tip
  | true => x.hub ∈ D.hubs ∧ D.hue t.val≠D.hue x.post.val ∧
    D.gap x.tip=1 ∧ (D.figures x.tip).q=8 ∧ (D.figures x.tip).D=0

structure OffsetPair (j : D.Area) (e : Bool) where
  first : D.Gate
  second : D.Gate
  left : D.Leg j first 0 D.StandardSix
  right : D.FarLeg j second
  diff : first ≠ second
  center : D.StandardSix j
  width : (D.clip right.hub).card+(D.clip right.tip).card=44
  tag : right.PriceCase e

theorem Rooted.single_parent {D : World} {r i h : D.Area} (s : D.Rooted r)
    (g : i ∈ D.sinkSet r) (a : ∀ p, i ∈ D.downstream p → p=h) : (D.joint i).card≤1 := by
  have w := (D.joint_degree i).1
  rw [s.sink_out g,card_empty,add_zero] at w
  have t : D.upstream i ⊆ {h} := fun p m => mem_singleton.mpr (a p (s.reverse_flow.mp m))
  rw [← w]
  exact (card_le_card t).trans (by simp)

theorem second_leg (a : D.Binary) (f : u ∈ D.joint h) (z : u ∈ D.joint j)
    (w : D.valence h u=0) (q : j≠h) (g : i ∈ D.downstream h)
    (n : i≠j) (d : (D.joint h).card=2) (r : (D.joint i).card≤1) :
    ∃ y : D.FarLeg j u, y.hub=h ∧ y.tip=i ∧
      u ∈ D.zeroPorts y.hub ∧ y.post ∈ D.zeroPorts y.hub := by
  obtain ⟨l,t,p,b,v⟩ := (D.at_downstream a).mp g
  have x : u≠t := by
    rintro rfl
    exact n ((D.other_unique a f b l).symm.trans (D.other_unique a f z q))
  have m : D.joint i={t} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr b)
      (by rw [card_singleton];exact r)).symm
  have o : D.joint h={u,t} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset f (singleton_subset_iff.mpr p))
    rw [card_pair x,d]
  exact ⟨⟨h,i,t,z,f,⟨l,m,p,D.binary_joint a p⟩,n,q.symm,x,o,D.binary_joint a z⟩,
    rfl,rfl,mem_filter.mpr ⟨f,w⟩,mem_filter.mpr ⟨p,v⟩⟩

end Hex.Honey.World
