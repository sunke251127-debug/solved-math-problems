import RadialMouth
import RadialSeam

/-! A single insertion law for the size histogram and for each ternary grouping, in the presence of any other pending loads. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {G : List Pose}
variable {M : Loads}

def LinearPair (t : Gauge) := ∀ x y, t {x,y}=t {x}+t {y}

theorem unit_pair (m : ℕ) : LinearPair (unitHit m) := by
  intro x y
  change (Multiset.count m ({x} + ({y} : Multiset ℕ)))=_
  exact Multiset.count_add ..

theorem three_pair (r : Multiset ℕ) : LinearPair (three r) := by
  intro x y
  simp [three]

noncomputable def addition (n H : ℕ) (t : Gauge) : ℕ :=
  if n=0 then 0 else
    bank (insert 0 (column tile pitch n)) 0 [(0,H-35*n-1)] t + t {2+(H-35*n)}

theorem zero_charge (L : Loads) (o : Pt) (t : Gauge) :
    value A ((o,0)::L) t=value A L t := by
  refine sum_congr rfl fun X _ => congrArg t ?_
  apply panel_congr rfl
  intro p _
  simp [charge]

theorem at_tip (g : Pose) (n : ℕ) :
    ahead g ∈ outer g (n+1) ∧ ahead g ≠ tip g := by
  have m : (-2,0) ∈ tile := by decide +kernel
  refine ⟨mem_insert_of_mem ?_,fun d => ?_⟩
  · rw [← ray_map,column]
    exact mem_image_of_mem g.map (mem_union_left _ m)
  exact (show ((-2,0) : Pt)≠0 by decide) (g.injective d)

theorem Plan.at_once (c : Plan A (g::G) k) (r : Bare A g)
    (l : OnBoard (A \ (outlet g).area) M) (t : Gauge) (a : LinearPair t) (n : ℕ) :
    value (A ∪ ray g n) M t=
      value A ((tip g,35*n)::M) t + addition n (A.card+35*n+loadSize M) t := by
  have s : OnBoard A M := fun b m => (mem_sdiff.mp (l b m)).1
  have h := c.bare List.mem_cons_self r
  cases n with
  | zero => simp [ray,column,addition,zero_charge]
  | succ n =>
    have b := c.dock (n+1)
    have h' : Good (A ∪ outer g (n+1)) := by rw [c.union];exact (c.next (n+1)).good
    obtain ⟨w,e⟩ := c.joint_info r n
    have d : Disjoint (outlet g).area (A \ (outlet g).area) :=
      disjoint_left.mpr (fun _ q y => (mem_sdiff.mp y).2 q)
    obtain ⟨u,v⟩ := at_tip g n
    have z := joint_panel b h h' w (hinge_in g) e u v s l
    have q := mouth_panel h d l (35*(n+1))
    have x := both_banks b h' s t
    have f := carry_bank g.chart (insert 0 (column tile pitch (n+1))) 0 (A.card-1+loadSize M) t
    rw [funext g.action,outer_map] at f
    change bank (outer g (n+1)) (tip g) [(tip g,A.card-1+loadSize M)] t=_ at f
    rw [f,outer_size,Nat.add_sub_cancel] at x
    rw [outer_size,Nat.add_sub_cancel] at z
    rw [← c.union,at_mouth h' w (hinge_in _),at_mouth c.good h.window h.start,z,q,a]
    have pos := card_pos.mpr (show A.Nonempty from ⟨_,b.left⟩)
    rw [addition,if_neg (Nat.succ_ne_zero _),
      show A.card+35*(n+1)+loadSize M-35*(n+1)=A.card+loadSize M by omega,
      show A.card+loadSize M-1=A.card-1+loadSize M by omega,
      show 2+A.card+loadSize M=2+(A.card+loadSize M) by omega]
    unfold bank at x
    rw [x]
    unfold bank
    omega

end Radial
end Hex.Honey
