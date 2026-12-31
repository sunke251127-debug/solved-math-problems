import FullTerminal
import TraceAttach
import StarCriterion

/-! A completed trace certifies a common area of degree at least the number of sockets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

namespace World
variable {D : World}

theorem trace_degree (hk : 3≤k) (a : Optimal D.A k)
    (z : StarTrace D.patch M ∅ p) : ∃ i, M.card ≤ (D.joint i).card := by
  obtain ⟨i,m⟩ := zone_here (varies_rest z.active)
  have select (s : ↥M) : ∃ t : ↥(D.joint i),
      portCells s.val ⊆ D.room t.val.val ∧
      ∀ u ∈ M, u≠s.val → Disjoint (verts (portCells u)) t.val.val.val := by
    obtain ⟨Y,r,w,h⟩ := z.done s.val s.property (notMem_empty _)
    obtain ⟨t,u,e,f⟩ := D.side_of_four hk a w
    exact ⟨⟨t,spoke_joint (z.near s.val s.property) m (r.trans u) e⟩,
      r.trans u,fun v g n => by dsimp only;rw [f];exact h v g n⟩
  choose f w using select
  have inj : Function.Injective f := by
    intro x y e
    by_contra h
    have d := (w y).2 x.val x.property (fun q => h (Subtype.ext q))
    have u := verts_mono (w x).1
    rw [D.end_verts (D.gate _),e] at u
    obtain ⟨_,_,_,l,b,_⟩ := z.near x.val x.property
    have r : Honey.corner l 0 ∈ verts (portCells x.val) :=
      mem_verts.mpr ⟨_,b,mem_corners.mpr ⟨_,rfl⟩⟩
    exact disjoint_left.mp d r (u r)
  exact ⟨i,by simpa using Fintype.card_le_of_injective f inj⟩

end World

theorem StarStage.finish (z : StarStage B A M ∅ p 12)
    (m : M.card=4) (c : A.card=H 12) : Class12 .star4 A := by
  obtain ⟨⟨P,N⟩,e,h,t,w⟩ := z.witness
  change P=areaOf A at e
  subst P
  let D : World := ⟨A,N,z.flat,h⟩
  have a : Optimal D.A 12 := needed_optimum (by decide : 1≤12) c z.flat rfl h w.need
  obtain ⟨i,g⟩ := World.trace_degree (D:=D) (by decide) a t
  rw [m] at g
  exact (D.star12_iff a).mpr ⟨i,g⟩

end Hex.Honey
