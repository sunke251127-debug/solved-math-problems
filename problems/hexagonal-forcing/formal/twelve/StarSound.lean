import JoinFour
import StarPairs

/-! Every candidate retained by the pair tests is a genuine member of the star class. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


variable {a u v : Panel}

theorem start_four (g : StarStart) :
    StarStage hubCells.toFinset hubCells.toFinset starSites.toFinset
      (insert postA (insert postB (insert postC (insert south4 ∅)))) (0,0) 0 := by
  rw [show insert postA (insert postB (insert postC (insert south4 ∅ : Finset Seat))) =
    starSites.toFinset by decide +kernel]
  exact g

theorem star_optimal (g : StarStart)
    (x : StarPanel postA a) (y : StarPanel postB u) (z : StarPanel postC v)
    (t : StarPanel south4 w) (e : Clear4 a.cells u.cells v.cells w.cells) :
    Class12 .star4 (starList a.cells u.cells v.cells w.cells).toFinset ∧
    (starList a.cells u.cells v.cells w.cells).Nodup := by
  have d₁ := disjoint_union_left.mpr ⟨y.free,e.ab.disj⟩
  have d₂ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨z.free,e.ac.disj⟩,e.bc.disj⟩
  have d₃ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨t.free,e.ad.disj⟩,e.bd.disj⟩,e.cd.disj⟩
  have c : hubCells.Nodup := by decide +kernel
  refine ⟨?_,fresh4 c x.data.2.1 y.data.2.1 z.data.2.1 t.data.2.1 x.free d₁ d₂ d₃⟩
  have r := (start_four g).join4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    x.limb y.limb z.limb t.limb x.far y.far z.far t.far e.ab e.ac e.ad e.bc e.bd e.cd
  have k := union_sizes4 (show hubCells.toFinset.card=13 by decide +kernel)
    x.size y.size z.size t.size x.free d₁ d₂ d₃
  simp only [starList,List.toFinset_append]
  exact r.finish (by decide +kernel) k

namespace Desk12
variable {D : Desk12} {q : Quad12}

theorem Approved.sound (h : D.Approved) (z : StarStart) (f : q ∈ D.candidates) :
    Class12 .star4 q.draw.toFinset ∧ q.draw.Nodup := by
  obtain ⟨a,b,c,d,e⟩ := h.located f
  exact star_optimal z (h.ax _ a) (h.by' _ b) (h.cz _ c) (h.dw _ d) e

end Desk12

end Hex.Honey.Grow
