import NonaBond
import RegionKey
import SixCells
import Junctions

/-! Recognition on the final graph, without building the global
reachability table for every pair of branches. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {D : World} {k l : ℕ} {U : Finset V} {S : Finset Pt}

def HasTriple (A : Finset Pt) := ∃ D : World, D.A=A ∧ (D.forks 3).Nonempty

namespace World

theorem uniform_block (h : UniformOn D.patch U) {v w : V} (x : v ∈ U) (y : w ∈ U) :
    D.lab v=D.lab w := by
  have step (i j) (p : i ∈ U) (q : j ∈ U) : D.le (D.lab i) (D.lab j) := by
    apply state_detect D.law
    intro f u t
    exact (h _ (D.write u) i p j q).symm.trans t
  exact D.law.anti (step v w x y) (step w v y x)

theorem pivot_end (p : PivotAt D.patch U true l) {v : V} (x : v ∈ U) :
    D.Ends (D.lab v) := by
  let f : State := fun w => if w ∈ U then true else false
  have t : Legal D.patch f := p.reset _ (legal_const D.patch false) _
    (fun _ _ m => if_neg m) (fun _ m => if_pos m)
  obtain ⟨z,w⟩ := D.read t
  have a : v ∈ D.U := (live_repr ..).mpr (p.live v x)
  right
  intro b e
  have h : f (D.rep b)=true := z _ b e ((w v a).trans (if_pos x))
  have i : D.rep b ∈ U := by simpa [f] using h
  exact (D.rep_lab b).symm.trans (uniform_block p.same i x)

theorem pivot_triple (a : Optimal D.A k) (hk : 3≤k)
    (s : S ⊆ D.A) (h : S.card=6) (p : PivotAt D.patch (verts S) true l) :
    ∃ t ∈ D.forks 3, D.room t.val=S := by
  obtain ⟨u,m⟩ := card_pos.mp (by omega : 0<S.card)
  have x : corner u 0 ∈ verts S := mem_verts.mpr ⟨u,m,mem_corners.mpr ⟨0,rfl⟩⟩
  let t : D.Gate := ⟨D.lab (corner u 0), D.inTops.mpr (pivot_end p x)⟩
  have i : S ⊆ D.room t.val := by
    intro y n
    refine D.inRoom.mpr ⟨s n,?_⟩
    intro v z
    have b : v ∈ verts S := mem_verts.mpr ⟨y,n,z⟩
    exact D.labelled.mpr ⟨verts_mono s b,uniform_block p.same b x⟩
  obtain ⟨_,b,c,_⟩ := D.six_cells hk a.2.2.1 a.2.2.2 t
  have := card_le_card i
  exact ⟨t,(D.at_fork 3).mpr (by omega),(eq_of_subset_of_card_le i (by omega)).symm⟩

end World
end Hex.Honey
