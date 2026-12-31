import CoveMap
import FrameReady
import TwoMarks

/-! The same verified quotient is used for orienting the clip and for every conditional lower bound at a supported exit. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Frontier Grow
variable {h n m d : ℕ} {R : Matrix m} {hop : Fin m → Fin m → Fin d}
  {L X : List Pt} {T : QuotientData h n m d} {i : Fin m} {s : Seat} {b : Bool}

theorem QuotientData.rigid_single {T : QuotientData h n 1 d}
    (p : 0<h) (ls : T.toLayout.lists L) (sh : T.Correct) (z : T.Good) : RigidPatch L.toFinset := by
  have e := T.toLayout.exact_cells ls
  obtain ⟨A,_,g,t⟩ := (T.toLayout.shell p sh).flat
  have u : A=L.toFinset := by ext v;exact Iff.of_eq (congrFun (g.symm.trans e) v)
  refine ⟨u ▸ t,_,e,T.toMesh.physical z.valid,?_⟩
  intro f y v hv w hw
  obtain ⟨r,_,j⟩ := T.read z f y
  rw [j v hv,j w hw,Subsingleton.elim (T.block v) (T.block w)]

theorem QuotientData.CenterTable.reset_cost (z : T.CenterTable L R hop)
    (s : Seat) (i : Fin m) (b : Bool) (U W : List (Row m))
    (h : Adj (Seat.lo s) (Seat.hi s)) (u : ∀ p ∈ Seat.cap s, p ∈ L)
    (w : ∀ p ∈ L, ∀ d : I, Hits (Seat.cap s) (corner p d) ↔ T.block (corner p d)=i)
    (a : simple R i b) (e : Floor R (fullMask m) (fullMask m) k U=true)
    (f : Floor R (absent i) (absent i) k W=true) :
    ResetCost (Seat.cap s).toFinset (L.toFinset \ (Seat.cap s).toFinset) (!b) k := by
  have x := T.socket_at z.layout h u w
  have v : (Seat.cap s).toFinset ⊆ L.toFinset := fun p m => List.mem_toFinset.mpr (u p (List.mem_toFinset.mp m))
  refine ⟨?_,disjoint_left.mpr (fun _ m v => (mem_sdiff.mp v).2 m),?_⟩
  · rw [union_sdiff_of_subset v];exact z.flat
  rw [union_sdiff_of_subset v]
  refine ⟨_,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_allows z.good z.law z.paths x a,?_⟩
  exact (T.score_open z.good z.law z.paths (fun p r => ⟨x.sub p r,(x.mark _ (x.sub p r)).mp r⟩) a e f).2

theorem ResetCost.normal (q : ResetCost (Seat.cap s).toFinset
    (L.toFinset \ (Seat.cap s).toFinset) b k) (g : Pose)
    (c : recolour (!tint g.turn) b=true)
    (u : basePair.toFinset.image g.map=(Seat.cap s).toFinset)
    (w : aligned X (without L (Seat.cap s)) g=true) : ResetCost basePair.toFinset X.toFinset true k := by
  have p := g.chart.inverse.reset_map q
  have v := same_iff.mp w
  rw [map_list,without_set] at v
  rw [← funext g.action] at u v
  rw [← v,← u,g.chart.unimage,g.chart.unimage,c] at p
  exact p

theorem ResetCost.turn (s : Seat) (h : ResetCost basePair.toFinset X.toFinset true k) :
    ResetCost (Seat.cap s).toFinset (turned s X).toFinset (tint s.2) k := by
  have u := s.pose.chart.reset_map h
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
