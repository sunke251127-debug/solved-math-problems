import WideSocket

/-! The open and completed socket invariants during the construction of a multi-arm star. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

noncomputable def portCells (s : Seat) := (Seat.cap s).toFinset
noncomputable def portUnion (R : Finset Seat) := R.biUnion fun s => verts (portCells s)

structure PortSet (M : Finset Seat) (B : Finset Pt) : Prop where
  sub : ∀ s ∈ M, portCells s ⊆ B
  disk : ∀ s ∈ M, Flat (portCells s)
  far : ∀ s ∈ M, ∀ t ∈ M, s≠t → Apart (portCells s) (portCells t)

structure UnusedPort (P : Patch) (s : Seat) : Prop where
  same : UniformOn P (verts (portCells s))
  reset : Permits P (verts (portCells s)) (tint s.2)

def AttachedPort (P : Patch) (M : Finset Seat) (s : Seat) : Prop :=
  ∃ Y, portCells s ⊆ Y ∧ SideEnd P Y (tint s.2) ∧
    ∀ t ∈ M, t≠s → Disjoint (verts (portCells t)) (verts Y)

structure StarTrace (P : Patch) (M R : Finset Seat) (p : Pt) : Prop where
  active : Varies P p
  near : ∀ s ∈ M, Spoke P p (portCells s)
  free : ∀ s ∈ R, UnusedPort P s
  done : ∀ s ∈ M, s ∉ R → AttachedPort P M s

structure StarStage (B A : Finset Pt) (M R : Finset Seat) (p : Pt) (k : ℕ) : Prop where
  part : PortSet M B
  sub : B ⊆ A
  pending : R ⊆ M
  flat : Flat A
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ StarTrace P M R p ∧
    FixedCost P (portUnion R) k

theorem PortSet.live (g : PortSet M B) (f : B ⊆ A) (e : P.C=areaOf A)
    (x : s ∈ M) (v : V) (m : v ∈ verts (portCells s)) : Live P.C v := by
  rw [e,← live_repr]
  exact verts_mono ((g.sub s x).trans f) m

theorem PortSet.dis (g : PortSet M B) (x : s ∈ M) (a : R ⊆ M) (d : s ∉ R) :
    Disjoint (verts (portCells s)) (portUnion R) := by
  apply disjoint_left.mpr
  intro v h u
  obtain ⟨t,z,y⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (g.far s x t (a z) (fun e => d (e.symm ▸ z))).vertices h y

theorem PortSet.lives (g : PortSet M B) (f : B ⊆ A) (e : P.C=areaOf A)
    (a : R ⊆ M) (v : V) (m : v ∈ portUnion R) : Live P.C v := by
  obtain ⟨s,h,u⟩ := mem_biUnion.mp m
  exact g.live f e (a h) v u

theorem UnusedPort.next (u : UnusedPort P t)
    (a : OverlapAt P Q U) (f : ∀ v ∈ verts (portCells t), Live P.C v)
    (d : Disjoint U (verts (portCells t))) : UnusedPort (overlay P Q U) t :=
  ⟨fun _ m => u.same _ (a.legal.mp m).1,a.permit_next u.reset f d⟩

end Hex.Honey
