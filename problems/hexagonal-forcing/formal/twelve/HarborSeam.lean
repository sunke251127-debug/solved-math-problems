import HarborCross

/-! The first slab converts the last domino into the fourth pattern. Its halo is supported on columns -1 through 3. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

def cap : Finset Pt := {0,(0,-1)}
def joint : Finset Pt := {0,(0,-1),(1,0),(2,-1)}
abbrev before : Pt := (-1,0)
abbrev after : Pt := (2,0)
def bridgePiece : Piece := ([(0,0),(0,1),(1,-1),(1,1)],[(0,-1),(0,2)])
def turn : Pose := ⟨(0,0),5,false⟩

theorem joint_window (v : joint ⊆ A) (s : spots A joint={before,after}) :
    joint ∈ windows A := by
  apply win.mpr
  refine ⟨bridgePiece,by decide +kernel,v,_,turn.chart,?_,?_⟩
  · rw [funext turn.action]
    decide +kernel
  rw [s,funext turn.action]
  decide +kernel

theorem cap_and_rim (a : Start A) (h : Mouth A cap 0 before) (w : Suffix S) :
    joint ∩ A=cap ∧ joint ⊆ A ∪ insert 0 S := by
  have d : cap ⊆ joint := by decide +kernel
  have e : joint ⊆ cap ∪ slab := by decide +kernel
  constructor
  · ext p
    rw [mem_inter]
    constructor
    · rintro ⟨m,n⟩
      refine (mem_union.mp (e m)).resolve_right ?_
      intro s
      have := (front_bound.2 p s).1
      have := (a.bound.2 p n).1
      omega
    exact fun u => ⟨d u,inside h.window u⟩
  exact e.trans (union_subset_union (inside h.window) (w.cover.trans (subset_insert ..)))

theorem cap_spots (a : Start A) (h : Mouth A cap 0 before) :
    spots A joint={before} := by
  have r : ∀ p ∈ halo joint, p.1≤0 → p ∈ halo cap := by decide +kernel
  ext p
  rw [spots,mem_inter,mem_singleton]
  constructor
  · rintro ⟨m,n⟩
    have v : p ∈ spots A cap := mem_inter.mpr ⟨m,r p n (a.bound.2 p m).1⟩
    rwa [h.halo,mem_singleton] at v
  rintro rfl
  exact ⟨h.step.1,by decide +kernel⟩

theorem Suffix.spots_join (w : Suffix S) : spots (insert 0 S) joint={after} := by
  have v : spots slab joint={after} := by decide +kernel
  have r : ∀ p ∈ halo joint, p.1≤3 := by decide +kernel
  rw [← v]
  ext p
  simp only [spots,mem_inter,mem_insert]
  apply and_congr_left
  intro m
  have l := r p m
  refine ⟨?_,fun h => .inr (w.cover h)⟩
  rintro (e|s)
  · exact ((in_halo.mp m).2 (e.symm ▸ (show (0 : Pt) ∈ joint by decide +kernel))).elim
  by_contra n
  have := w.far p s n
  omega

theorem bridge (a : Start A) (h : Mouth A cap 0 before) (w : Suffix S)
    (g : Good (A ∪ insert 0 S)) : Bridge A (insert 0 S) cap joint 0 before {after} := by
  have v : spots (A ∪ insert 0 S) joint={before,after} := by
    rw [spots,union_inter_distrib_right]
    change spots A joint ∪ spots (insert 0 S) joint=_
    rw [cap_spots a h,w.spots_join]
    decide +kernel
  obtain ⟨d,e⟩ := cap_and_rim a h w
  exact ⟨a.join w g,g,joint_window e v,by decide +kernel,v,d,
    singleton_subset_iff.mpr (mem_insert_of_mem (w.cover (by decide +kernel))),by decide +kernel⟩

theorem family (a : Start A) (b : Start B) (t : Twins A B cap 0 before) (n : ℕ) :
    ∃ X Y, Collision X Y (14+4*n) := by
  cases n with
  | zero => exact ⟨_,_,t.base (k:=14) (by decide) a.opt b.opt⟩
  | succ n =>
    obtain ⟨S,w,g⟩ := tails n
    have hk : 3≤14+4*(n+1) := by omega
    exact ⟨_,_,t.replace (bridge a t.first w ⟨_,hk,g _ a⟩)
      (bridge b t.second w ⟨_,hk,g _ b⟩) hk (g _ a) (g _ b)⟩

end Harbors

end Hex.Honey
