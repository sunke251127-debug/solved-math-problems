import ThreeSocket
import TollFloor

/-! From the three terminal bits and the eight floors to a conditional
pin bound at the centre. All three openings have the same colour. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

theorem CenterTable.three (e : T.CenterTable L R hop)
    (a : T.Socket X i) (b : T.Socket Y j) (c : T.Socket Z r)
    (u : X ⊆ L.toFinset) (v : Y ⊆ L.toFinset) (w : Z ⊆ L.toFinset)
    (ab : Apart X Y) (ac : Apart X Z) (bc : Apart Y Z)
    (s : simple R i false) (t : simple R j false) (l : simple R r false)
    (ni : i ∉ decode m z) (nj : j ∉ decode m z) (nr : r ∉ decode m z)
    (p : Discounts R z (fun g => k-debit (g i)-debit (g j)-debit (g r))) :
    ThreeCredit L.toFinset X Y Z k := by
  refine ⟨e.flat,a.flat,b.flat,c.flat,u,v,w,ab,ac,bc,T.patch,
    T.toLayout.exact_cells e.layout,T.toMesh.physical e.good.valid,
    T.socket_held e.good a,T.socket_held e.good b,T.socket_held e.good c,
    T.socket_allows e.good e.law e.paths a s,T.socket_allows e.good e.law e.paths b t,
    T.socket_allows e.good e.law e.paths c l,?_⟩
  refine e.discount (target:=fun f => k-toll (verts X) true f-toll (verts Y) true f-
    toll (verts Z) true f) ?_ ?_ p ?_
  · intro x m
    rcases mem_union.mp m with n|n
    · exact a.sub _ n
    exact (mem_union.mp n).elim (b.sub _) (c.sub _)
  · intro x m
    rcases mem_union.mp m with n|n
    · rw [(a.mark _ (a.sub _ n)).mp n]
      exact ni
    rcases mem_union.mp n with y|y
    · rw [(b.mark _ (b.sub _ y)).mp y]
      exact nj
    rw [(c.mark _ (c.sub _ y)).mp y]
    exact nr
  intro f g y
  dsimp only
  rw [a.charge e.good y,b.charge e.good y,c.charge e.good y]

end Hex.Honey.QuotientData
