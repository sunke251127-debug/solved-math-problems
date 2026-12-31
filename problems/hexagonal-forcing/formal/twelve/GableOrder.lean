import GableRead
import ReefMotion

/-! Recover the marked centre including both attachment pairs. The roles may interchange only for equal reverse lengths. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Gable
open Shores Books
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m k : ℕ} {Z W : Stock}

abbrev Located (n m : ℕ) (A : Finset Pt) (D : List Pt) (s t : Seat) (X Y : Finset Pt) :=
  Shores.Gable.Dual n m A D.toFinset (cap s) (cap t) X Y

def SamePost (g : Pose) (s t u v : Seat) :=
  (cap s).image g.map=cap u ∧ (cap t).image g.map=cap v

instance (g : Pose) (s t u v : Seat) : Decidable (SamePost g s t u v) := by
  unfold SamePost
  infer_instance

def Lock (n m : ℕ) (D : List Pt) (s t : Seat) :=
  0<D.toFinset.card ∧ ∀ i : I, ∀ b : Bool,
    let g := Reef.switchPose D.toFinset D.toFinset i b
    same (D.map g.map) D=true →
      (SamePost g s t s t → g=identity) ∧ (n=m → ¬ SamePost g s t t s)

instance : Decidable (Lock n m D s t) := by
  unfold Lock
  dsimp only
  infer_instance

theorem preserved (a : Located n m A D s t X Y) (w : Located n m B E u v U V)
    (f : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧
      ((SamePost g s t u v ∧ X.image g.map=U ∧ Y.image g.map=V) ∨
       (n=m ∧ SamePost g s t v u ∧ X.image g.map=V ∧ Y.image g.map=U)) := by
  have q : Shores.Gable.Dual n m B (D.toFinset.image g.map)
      ((cap s).image g.map) ((cap t).image g.map) (X.image g.map) (Y.image g.map) := by
    rw [f,← funext g.action]
    exact a.map _
  rcases q.matching w with ⟨a,b,e₁,e₂⟩|⟨l,a,b,e₁,e₂⟩
  · exact ⟨by rw [← w.core,← q.core,e₁,e₂],.inl ⟨⟨a,b⟩,e₁,e₂⟩⟩
  exact ⟨by rw [← w.core,← q.core,e₁,e₂,union_comm],.inr ⟨l,⟨a,b⟩,e₁,e₂⟩⟩

theorem locked (r : Lock n m D s t) (a : Located n m A D s t X Y)
    (w : Located n m B D s t U V) (f : B=A.image g.map) :
    g.map=id ∧ X=U ∧ Y=V := by
  obtain ⟨e,h⟩ := preserved a w f
  have o := r.2 g.turn g.mirror
  dsimp only at o
  rw [Reef.fixedBetween r.1 e] at o
  obtain ⟨z,b⟩ := o (same_iff.mpr (by rw [map_list];exact e.symm))
  rcases h with ⟨p,x,y⟩|⟨l,p,_,_⟩
  · have v : g.map=id := by rw [z p];exact funext fun x => zero_add x
    rw [v,image_id] at x y
    exact ⟨v,x,y⟩
  exact (b l p).elim

variable {P : Finset Pt → Prop}

structure Lined (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt)
    (s t : Seat) (L M : List Panel) : Prop where
  left : Cliff.Names L
  right : Cliff.Names M
  fixed : Lock n m D s t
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
  obtain ⟨_,e₁,e₂⟩ := locked a.fixed f l c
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
    obtain ⟨q,_⟩ := locked a.fixed l l c
    exact (Bool.false_ne_true ((f.off g q).symm.trans h)).elim
  rintro ⟨t,_⟩
  exact (Bool.false_ne_true (Bool.and_eq_true_iff.mp t).1).elim

end Grow.Saddle.Gauge.Gable
end Hex.Honey
