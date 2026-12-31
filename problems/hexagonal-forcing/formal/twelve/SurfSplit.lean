import SurfMark
import HarborMouth

/-! Only private windows contribute to the degree statistic. The four-cell window at the join has no contribution on either bank. -/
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

noncomputable def muted (A : Finset Pt) (o : Pt) := lit (ground A) (away A o)

theorem Dock.local_pend (b : Dock A B o) (a : Good (A ∪ B)) (v : X ∈ windows (A ∪ B))
    (j : o ∈ X) (u : X.card≠2) (w : Y ⊆ Harbors.remain A X o) :
    pend (windows (A ∪ B)) Y=pend (away A o) Y := by
  unfold pend
  congr 1
  ext U
  rw [mem_filter,mem_filter]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨(mem_filter.mp (b.up h.1)).1,h.2⟩⟩
  obtain ⟨t,r,p,m,z⟩ := h
  have g : o ∉ U := by
    intro q
    rw [a.unique v t j q] at u
    exact u r
  have s : U ∈ away (A ∪ B) o := mem_filter.mpr ⟨t,g⟩
  rw [(b.split a).1] at s
  apply (mem_union.mp s).resolve_right
  intro y
  obtain ⟨⟨x,i,d⟩,_⟩ := in_halo.mp z
  obtain ⟨f,l,_⟩ := mem_filter.mp (w m)
  rcases b.edge p f x (inside (mem_filter.mp y).1 i) d.symm with e|e
  · exact l (e.symm ▸ j)
  exact g (e ▸ i)

theorem Dock.intensity (b : Dock A B o) (a : Good (A ∪ B)) (v : X ∈ windows (A ∪ B))
    (j : o ∈ X) (u : X.card≠2) {x : Pt} (m : x ∈ Harbors.remain A X o) :
    bright (component (ground (A ∪ B)) x) (windows (A ∪ B)) =
      bright (component (Harbors.remain A X o) x) (away A o) := by
  obtain ⟨e,z⟩ := b.rest a v j
  rw [e,z.left m,bright,bright,b.local_pend a v j u (flooded m).2.1]

theorem Dock.add_light (b : Dock A B o) (a : Good (A ∪ B)) (v : X ∈ windows (A ∪ B))
    (j : o ∈ X) (u : X.card≠2) :
    beacon (A ∪ B) =
      lit (Harbors.remain A X o) (away A o)+lit (Harbors.remain B X o) (away B o) := by
  obtain ⟨e,z⟩ := b.rest a v j
  unfold beacon lit
  conv => lhs;arg 1;rw [e]
  rw [sum_union z.1]
  congr 1
  · exact sum_congr rfl fun _ m => b.intensity a v j u m
  rw [union_comm]
  exact sum_congr rfl fun _ m =>
    b.swap.intensity (by rwa [union_comm]) (by rwa [union_comm]) j u m

theorem Bridge.charge (b : Bridge A B X Y o p R) (h : Mouth A X o p) (c : Y.card≠2) :
    beacon (A ∪ B)=muted A o + lit (remain B Y o) (away B o) := by
  rw [b.dock.add_light b.good b.rim b.start c,same_remain b.matchCap,muted,
    h.good.rest h.window h.start]

end Harbors

end Hex.Honey
