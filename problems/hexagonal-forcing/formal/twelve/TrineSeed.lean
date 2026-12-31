import Mounted
import TrineRise
import TrineCert

/-! Certificates for a seed with a movable exit. A single full
histogram is used for both the minimum and the open-end bound. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

structure TrineSeed (T : QuotientData h n m d) (A : List Pt) (R : Matrix m)
    (o : Pt) (k : ℕ) : Prop where
  tile : FirstTile h k T.patch o
  sites : T.inside=areaOf A.toFinset
  ok : T.Good
  law : OrderLaw R.rel
  states : ∀ f, T.links.Valid f ↔ OrderStates R.rel f

theorem full_floor {P : Poly} {U : List (Row m)}
    (f : R.certify P U=true) (a : Poly.first P=k) :
    Floor R (fullMask m) (fullMask m) k U=true := by
  cases U with
  | nil => contradiction
  | cons u us =>
    rw [Matrix.certify,Bool.and_eq_true,decide_eq_true_eq] at f
    rw [Floor,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨f.1.1,f.1.2.1,by rw [f.1.2.2,a]⟩,f.2⟩

theorem seed_ok {P : Poly} {hop : Fin m → Fin m → Fin d} {U V' : List (Row m)}
    (fit : T.Fit) (cells : T.lists A) (law : R.legal) (arcs : T.links.accounts R hop)
    (right : T.Exit o) (pm : T.pairedAt o) (dst : simple R (T.block (B o)) true)
    (rows : R.certify P U=true) (min : Poly.first P=k)
    (cut : Floor R (absent (T.block (B o))) (absent (T.block (B o))) k V'=true) :
    TrineSeed T A R o k := by
  have m := T.toMesh.physical fit.good.valid
  exact ⟨⟨T.toLayout.shell fit.positive fit.shell,m,
    T.initial_change fit.good law arcs (black (m.adjacent _ _ pm)) dst (full_floor rows min) cut,
    Layout.exit_ok right,pm⟩,T.toLayout.exact_cells cells,fit.good,R.law law,
    T.links.same_states R hop arcs⟩

/-- The retraction sends every new vertex to the block at the exit. -/
noncomputable def backLabel (T : QuotientData h n m d) (o : Pt) (v : V) :=
  if Live T.inside v then T.block v else T.block (B o)

noncomputable def oldBlock (T : QuotientData h n m d) (D : World) (x : Fin m) :=
  D.lab (T.representative x)

structure TrineCopy (T : QuotientData h n m d) (A : List Pt) (R : Matrix m)
    (o : Pt) (D : World) : Prop where
  sites : T.inside=areaOf A.toFinset
  ok : T.Good
  law : OrderLaw R.rel
  edge : lineEnd T.inside o
  inside : ∀ z, T.inside z → z ∈ D.A
  left : ∀ z : Pt, z ∈ D.A → z.1≤o.1 → T.inside z
  live : ∀ v, Live T.inside v → v ∈ D.U
  read : ∀ g, OrderStates D.le g → ∃ f, OrderStates R.rel f ∧
    ∀ v, Live T.inside v → g (D.lab v)=f (T.block v)
  write : ∀ f, OrderStates R.rel f → ∃ g, OrderStates D.le g ∧
    ∀ v ∈ D.U, g (D.lab v)=f (backLabel T o v)

theorem TrineSeed.copy (a : TrineSeed T A R o k) (b : RightExtension T.patch o D.patch p) :
    TrineCopy T A R o D := by
  refine ⟨a.sites,a.ok,a.law,a.tile.last,b.cells,b.old,fun _ m => D.live_iff.mp (b.live m),?_,?_⟩
  · intro g l
    obtain ⟨f,t,w⟩ := T.read a.ok _ (b.restrict _ (D.write l))
    exact ⟨f,(a.states f).mp t,w⟩
  intro f l
  obtain ⟨u,c,_,v,w⟩ := b.extend _ (T.write a.ok ((a.states f).mpr l))
  obtain ⟨s,t⟩ := D.read c
  refine ⟨_,s,fun z r => (t z r).trans ?_⟩
  unfold backLabel
  split
  next y => exact v z y
  next y => exact w z (D.live_iff.mpr r) y

theorem TrineSeed.iterate (a : TrineSeed T A R o k) (hk : 3≤k)
    (size : h=H k) (j : ℕ) :
    ∃ D : World, Optimal D.A (k+4*j) ∧ TrineCopy T A R o D := by
  obtain ⟨D,u,_,v⟩ := a.tile.extend_minimal hk size j
  exact ⟨D,u,a.copy v⟩

end Hex.Honey
