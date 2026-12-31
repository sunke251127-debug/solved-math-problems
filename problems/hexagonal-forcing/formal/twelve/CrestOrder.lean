import CrestTrace

/-! An ordered certificate for two branches when the shorter side occurs twice. Recover the centre and both attachments before counting. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge.Swift
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}


abbrev Located (n m : ℕ) (A : Finset Pt) (D : List Pt) (s t : Seat) (X Y : Finset Pt) :=
  Shores.Trace (2+n) (2+m) A D.toFinset (cap s) (cap t) X Y

theorem preserved (a : Located n m A D s t X Y) (w : Located n m B E u v U V)
    (f : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Align g s t u v ∧
      X.image g.map=U ∧ Y.image g.map=V := by
  have q : Shores.Trace (2+n) (2+m) B (D.toFinset.image g.map)
      ((cap s).image g.map) ((cap t).image g.map) (X.image g.map) (Y.image g.map) := by
    rw [f,← funext g.action]
    exact a.map _
  obtain ⟨b,f₁,f₂,l,r⟩ := q.compare w
  have touch {I J : Finset Pt} (p : I.Nonempty) (eq : I=J) : Touching I J := by
    obtain ⟨x,h⟩ := p
    exact ⟨x,h,eq ▸ h⟩
  exact ⟨b.symm,⟨touch q.one f₁,touch q.two f₂⟩,l,r⟩

variable {P : Finset Pt → Prop}

structure Lined (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt)
    (s t : Seat) (L M : List Panel) : Prop where
  left : Keys L
  right : Keys M
  fixed : FixedOrder D s t
  draw : ∀ x ∈ L, ∀ y ∈ M, clearPair x y=true →
    P (D++x.cells++y.cells).toFinset ∧ Located n m (D++x.cells++y.cells).toFinset D s t
      x.cells.toFinset y.cells.toFinset

theorem Lined.unique (a : Lined P n m D s t L M)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ M)
    (u : Allowed false x y=true) (v : Allowed false z r=true)
    (h : Congruent (D++x.cells++y.cells).toFinset (D++z.cells++r.cells).toFinset) :
    x.ix=z.ix ∧ y.ix=r.ix := by
  obtain ⟨o,c⟩ := Congruent.pose_iff.mp h
  have f := (a.draw _ i _ j (allowed u).2).2
  have l := (a.draw _ p _ q (allowed v).2).2
  obtain ⟨e,o',e₁,e₂⟩ := preserved f l c
  have eq := a.fixed _ e o'
  rw [eq,image_id] at e₁ e₂
  exact ⟨a.left.number i p e₁,a.right.number j q e₂⟩

theorem Lined.separated (a : Lined P n m D s t L M) :
    (layouts false D L M).Pairwise Distinct := by
  unfold layouts
  rw [List.pairwise_flatMap]
  constructor
  · intro x i
    rw [List.pairwise_map,List.pairwise_filter]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.right.positions)
    intro y r j q ne u v h
    exact ne (a.unique i j i q u v h).2
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.left.positions)
  intro x z i p ne x₀ a₀ z₀ b₀
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp a₀
  obtain ⟨r,q,rfl⟩ := List.mem_map.mp b₀
  obtain ⟨s,u⟩ := List.mem_filter.mp j
  obtain ⟨t,v⟩ := List.mem_filter.mp q
  exact fun h => ne (a.unique i s p t u v h).1

theorem Lined.measure (a : Lined P n m D s t L M) (z : Charted false L M d k) :
    Measured (layouts false D L M) (tally d k identity) := by
  refine ⟨(rows_length _ _ _ _).trans z.rows,?_⟩
  intro f
  rw [f.of_tally,← z.fixed]
  apply number_chosen
  intro x i y j w
  apply Bool.eq_iff_iff.mpr
  rw [chosen,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨g,h,c⟩
    have l := (a.draw x i y j (allowed w).2).2
    obtain ⟨q,p,_⟩ := preserved l l c
    exact (Bool.false_ne_true ((f.off g (a.fixed g q p)).symm.trans h)).elim
  rintro ⟨t,_⟩
  exact (Bool.false_ne_true (Bool.and_eq_true_iff.mp t).1).elim

end Grow.Saddle.Gauge.Swift
end Hex.Honey
