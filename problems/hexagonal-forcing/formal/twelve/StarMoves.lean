import FourMoves

/-! Three reorderings used to normalize an arbitrary choice of the four branches. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Desk12
variable {D : Desk12} {q : Quad12}

structure ByHalf (D : Desk12) (g : Pose) : Prop where
    center : KeepsHub g
    ax : MoveBoard g D.b D.a
    by' : MoveBoard g D.a D.b
    cz : MoveBoard g D.d D.c
    dw : MoveBoard g D.c D.d

theorem ByHalf.lower (x : ByHalf D g) (y : D.Located q)
    (min : ∀ r, D.Located r → Congruent q.draw.toFinset r.draw.toFinset → q.rank≤r.rank) :
    q.rank ≤ Quad12.score q.b.ix q.a.ix q.d.ix q.c.ix := by
  obtain ⟨a',am,aw⟩ := x.ax _ y.b
  obtain ⟨b',bm,bw⟩ := x.by' _ y.a
  obtain ⟨c',cm,cw⟩ := x.cz _ y.d
  obtain ⟨d',dm,dw⟩ := x.dw _ y.c
  have z : D.Located ⟨a',b',c',d'⟩ :=
    ⟨am,bm,cm,dm,aw.apart bw y.apart.ab.symm,
      aw.apart cw y.apart.bd,
      aw.apart dw y.apart.bc,
      bw.apart cw y.apart.ad,
      bw.apart dw y.apart.ac,
      cw.apart dw y.apart.cd.symm⟩
  have f : q.draw.toFinset=(Quad12.mk q.b q.a q.d q.c).draw.toFinset := by
    simp only [Quad12.draw,starList,List.toFinset_append]
    ac_rfl
  have e := min _ z (by rw [f]; exact Quad12.follow x.center aw bw cw dw)
  change q.rank ≤ Quad12.score a'.ix b'.ix c'.ix d'.ix at e
  rwa [aw.1,bw.1,cw.1,dw.1] at e

structure BySwap (D : Desk12) (g : Pose) : Prop where
    center : KeepsHub g
    ax : MoveBoard g D.d D.a
    by' : MoveBoard g D.c D.b
    cz : MoveBoard g D.b D.c
    dw : MoveBoard g D.a D.d

theorem BySwap.lower (x : BySwap D g) (y : D.Located q)
    (min : ∀ r, D.Located r → Congruent q.draw.toFinset r.draw.toFinset → q.rank≤r.rank) :
    q.rank ≤ Quad12.score q.d.ix q.c.ix q.b.ix q.a.ix := by
  obtain ⟨a',am,aw⟩ := x.ax _ y.d
  obtain ⟨b',bm,bw⟩ := x.by' _ y.c
  obtain ⟨c',cm,cw⟩ := x.cz _ y.b
  obtain ⟨d',dm,dw⟩ := x.dw _ y.a
  have z : D.Located ⟨a',b',c',d'⟩ :=
    ⟨am,bm,cm,dm,aw.apart bw y.apart.cd.symm,
      aw.apart cw y.apart.bd.symm,
      aw.apart dw y.apart.ad.symm,
      bw.apart cw y.apart.bc.symm,
      bw.apart dw y.apart.ac.symm,
      cw.apart dw y.apart.ab.symm⟩
  have f : q.draw.toFinset=(Quad12.mk q.d q.c q.b q.a).draw.toFinset := by
    simp only [Quad12.draw,starList,List.toFinset_append]
    ac_rfl
  have e := min _ z (by rw [f]; exact Quad12.follow x.center aw bw cw dw)
  change q.rank ≤ Quad12.score a'.ix b'.ix c'.ix d'.ix at e
  rwa [aw.1,bw.1,cw.1,dw.1] at e

structure ByCross (D : Desk12) (g : Pose) : Prop where
    center : KeepsHub g
    ax : MoveBoard g D.c D.a
    by' : MoveBoard g D.d D.b
    cz : MoveBoard g D.a D.c
    dw : MoveBoard g D.b D.d

theorem ByCross.lower (x : ByCross D g) (y : D.Located q)
    (min : ∀ r, D.Located r → Congruent q.draw.toFinset r.draw.toFinset → q.rank≤r.rank) :
    q.rank ≤ Quad12.score q.c.ix q.d.ix q.a.ix q.b.ix := by
  obtain ⟨a',am,aw⟩ := x.ax _ y.c
  obtain ⟨b',bm,bw⟩ := x.by' _ y.d
  obtain ⟨c',cm,cw⟩ := x.cz _ y.a
  obtain ⟨d',dm,dw⟩ := x.dw _ y.b
  have z : D.Located ⟨a',b',c',d'⟩ :=
    ⟨am,bm,cm,dm,aw.apart bw y.apart.cd,
      aw.apart cw y.apart.ac.symm,
      aw.apart dw y.apart.bc.symm,
      bw.apart cw y.apart.ad.symm,
      bw.apart dw y.apart.bd.symm,
      cw.apart dw y.apart.ab⟩
  have f : q.draw.toFinset=(Quad12.mk q.c q.d q.a q.b).draw.toFinset := by
    simp only [Quad12.draw,starList,List.toFinset_append]
    ac_rfl
  have e := min _ z (by rw [f]; exact Quad12.follow x.center aw bw cw dw)
  change q.rank ≤ Quad12.score a'.ix b'.ix c'.ix d'.ix at e
  rwa [aw.1,bw.1,cw.1,dw.1] at e

end Desk12

end Hex.Honey.Grow
