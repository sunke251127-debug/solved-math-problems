import CliffExact

/-! An ordered two-arm assembly using the more discriminating code on the left. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge.Cliff
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

variable {P : Finset Pt → Prop}

structure Indexed (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt)
    (s t : Seat) (L M : List Panel) : Prop where
  left : Names L
  right : Keys M
  fixed : FixedOrder D s t
  draw : ∀ x ∈ L, ∀ y ∈ M, clearPair x y=true →
    P (D++x.cells++y.cells).toFinset ∧ Directed n m (D++x.cells++y.cells).toFinset D s t
      x.cells.toFinset y.cells.toFinset

theorem Indexed.unique (a : Indexed P n m D s t L M)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ M)
    (u : Allowed false x y=true) (v : Allowed false z r=true)
    (h : Congruent (D++x.cells++y.cells).toFinset (D++z.cells++r.cells).toFinset) :
    x.ix=z.ix ∧ y.ix=r.ix := by
  obtain ⟨o,c⟩ := Congruent.pose_iff.mp h
  have f := (a.draw _ i _ j (allowed u).2).2
  have l := (a.draw _ p _ q (allowed v).2).2
  have eq := f.fixed l a.fixed c
  have q₀ := carry f.witness c
  rw [eq,image_id,image_id,image_id,image_id,image_id] at q₀
  obtain ⟨e₁,e₂⟩ := q₀.same l.witness
  exact ⟨a.left.number i p e₁,a.right.number j q e₂⟩

theorem Indexed.separated (a : Indexed P n m D s t L M) :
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

theorem Indexed.measure (a : Indexed P n m D s t L M) (z : Charted false L M d k) :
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
    exact (Bool.false_ne_true ((f.off g (l.fixed l a.fixed c)).symm.trans h)).elim
  rintro ⟨t,_⟩
  exact (Bool.false_ne_true (Bool.and_eq_true_iff.mp t).1).elim

theorem Indexed.listed (a : Indexed P n m D s t L M)
    (l : Accepts D s Z L) (r : Accepts D t W M) (c : Charted false L M d 0) :
    Listed P n m D Z W ⟨(s,t),layouts false D L M,tally d 0 identity⟩ := by
  refine ⟨⟨?_,?_,a.separated,?_,a.measure c⟩,?_⟩
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact (a.draw x u y v f).1
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact ⟨_,_,(a.draw x u y v f).2.witness⟩
  · intro X i u Y j p q
    obtain ⟨x,h,f⟩ := l _ i u
    obtain ⟨y,z,m⟩ := r _ j p
    apply c.within (fun h => (Bool.false_ne_true h).elim)
    exact ⟨x,h,y,z,by rw [f,m];exact q,by rw [f,m];exact Congruent.refl _⟩
  intro E i
  obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
  exact ⟨_,_,(a.draw x u y v f).2⟩

end Grow.Saddle.Gauge.Cliff
end Hex.Honey
