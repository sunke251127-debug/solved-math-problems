import ShorePair
import Ledger12

/-! Grid symmetries of a marked two-arm assembly must preserve or exchange the individually reconstructed cap sets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

abbrev Seal (d e : ℕ) (A : Finset Pt) (D : List Pt) (s t : Seat) (X Y : Finset Pt) :=
  Shores.Pair d e A D.toFinset (cap s) (cap t) X Y

theorem carry (a : Seal d e A D s t X Y) (f : B=A.image g.map) :
    Shores.Pair d e B (D.toFinset.image g.map)
      ((cap s).image g.map) ((cap t).image g.map) (X.image g.map) (Y.image g.map) := by
  rw [f,← funext g.action]
  exact a.map _

theorem allowed_turns (a : Seal d e A D s t X Y) (j : Seal d e B E u v U V)
    (f : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Pairs g s t u v := by
  have w := carry a f
  refine ⟨j.center w,?_⟩
  have l {I J : Finset Pt} (m : I.Nonempty) (g : I=J) : Touching I J := by
    obtain ⟨p,b⟩ := m
    exact ⟨p,b,g ▸ b⟩
  rcases w.matching j with q|q
  · exact .inl ⟨l w.one q.1,l w.other q.2.1⟩
  exact .inr ⟨l w.one q.1,l w.other q.2.1⟩

structure Keys (L : List Panel) : Prop where
  positions : (L.map Panel.ix).Nodup
  keys : (L.map line).Nodup
  cells : ∀ x ∈ L, x.cells.Nodup

theorem Keys.number (q : Keys L) (i : x ∈ L) (j : y ∈ L)
    (e : x.cells.toFinset=y.cells.toFinset) : x.ix=y.ix := by
  have r := congrArg (fun U : Finset Pt => ∑ p ∈ U, value p) e
  dsimp only at r
  rw [List.sum_toFinset _ (q.cells _ i),
      List.sum_toFinset _ (q.cells _ j)] at r
  exact congrArg Panel.ix (identify q.keys i j r)

theorem Keys.transfer (q : Keys L) (a : mirrorSide g M L)
    (i : x ∈ M) (j : y ∈ L) (e : x.cells.toFinset.image g.map=y.cells.toFinset) :
    x.ix=y.ix := by
  obtain ⟨z,k,f,p⟩ := a _ i
  have d := same_iff.mp p
  rw [map_list] at d
  exact f.trans (q.number k j (d.symm.trans e))



theorem cross (a : Seal d e A D s t x.cells.toFinset y.cells.toFinset)
    (j : Seal d e B D s t z.cells.toFinset r.cells.toFinset) (f : B=A.image g.map)
    (w : Exchange D s t L M g) (l : Keys L) (m : Keys M)
    (i : x ∈ L) (u : y ∈ M) (p : z ∈ L) (q : r ∈ M) :
    x.ix=r.ix ∧ y.ix=z.ix := by
  have v := carry a f
  rw [w.lr,w.rl] at v
  obtain ⟨s,t⟩ := v.same j.rev
  exact ⟨m.transfer w.left i q s,l.transfer w.right u p t⟩

end Grow.Saddle.Gauge

end Hex.Honey
