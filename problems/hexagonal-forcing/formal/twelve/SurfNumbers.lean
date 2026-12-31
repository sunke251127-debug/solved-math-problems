import SurfFamily
import SkeletonMotion
import OneMass


/-! Exact counts for the two drawings in each family at its first order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 26000000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

open Books.Estuary

open Books.Skeleton Frontier

structure Totals (A : Finset Pt) (k n d : ℕ) : Prop where
  sets : (maxima A).card=n
  least : frequency A k=d

theorem count_at {L W : List Pt} {P : Poly} {h n d : ℕ} (r : Report L h P)
    (e : L.map (fun z => o+z)=W) (v : Poly.total P=n) (j : Poly.atD P k=d) :
    Totals W.toFinset k n d := by
  have y : translated L.toFinset o=W.toFinset := by
    rw [← e,translated]
    ext p
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  have c : Congruent L.toFinset W.toFinset := ⟨_,(⟨o,0,false⟩ : Pose).chart,y.symm⟩
  exact ⟨c.max_count.trans (r.count.trans v),(c.frequencies k).trans ((r.bins _).trans j)⟩

structure Different (A B : Finset Pt) (k n d j m : ℕ) : Prop where
  left : Optimal A k
  right : Optimal B k
  equal : ∀ r, (read A r).card=(read B r).card
  distinct : ¬ Same A B
  counts : Totals A k n d ∧ Totals B k j m
  unequal : n ≠ j ∧ d ≠ m

theorem contrast {b c u v n d j m : ℕ} {l : List Tag}
    (a : Launch A k b c l) (z : Launch B k u v l) (g : b≠u)
    (p : Totals A k n d) (q : Totals B k j m) (e : n ≠ j ∧ d ≠ m) :
    Different A B k n d j m := by
  refine ⟨a.base.opt,z.base.opt,?_,?_,⟨p,q⟩,e⟩
  · intro r
    rw [a.endcap.root,z.endcap.root,a.record,z.record]
  rintro ⟨D,E,rfl,rfl,h⟩
  exact g (a.light.symm.trans ((beacon_tree a.base.good z.base.good h).trans z.light))

end Harbors

end Hex.Honey
