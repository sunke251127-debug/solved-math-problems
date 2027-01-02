import ShoreTurns

/-! Recover a complete pair of branch indices in a grid of assemblies, modulo its only allowed exchange. -/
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

variable {P : Finset Pt → Prop}

structure Grid (P : Finset Pt → Prop) (d e : ℕ) (D : List Pt) (s t : Seat)
    (L M : List Panel) (b : Bool) (g : Pose) : Prop where
  left : Keys L
  right : Keys M
  motions : MotionRule D s t L M b g
  draw : ∀ x ∈ L, ∀ y ∈ M, clearPair x y=true →
    P (D++x.cells++y.cells).toFinset ∧ Seal d e (D++x.cells++y.cells).toFinset D s t
      x.cells.toFinset y.cells.toFinset

theorem Grid.moves (a : Grid P d e D s t L M b g) : CanSwap b D L M :=
  fun h => ⟨_,(a.motions.2 h).centre,(a.motions.2 h).left,(a.motions.2 h).right⟩

theorem Grid.unique (a : Grid P d e D s t L M b g)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ M)
    (u : Allowed b x y=true) (v : Allowed b z r=true)
    (h : Congruent (D++x.cells++y.cells).toFinset (D++z.cells++r.cells).toFinset) :
    x.ix=z.ix ∧ y.ix=r.ix := by
  obtain ⟨o,c⟩ := Congruent.pose_iff.mp h
  obtain ⟨m,w⟩ := allowed u
  obtain ⟨n,t'⟩ := allowed v
  have f := (a.draw _ i _ j w).2
  have l := (a.draw _ p _ q t').2
  obtain ⟨k,r⟩ := allowed_turns f l c
  rcases a.motions.1 o k r with eq|⟨ub,rfl⟩
  · have k := carry f c
    rw [eq,image_id,image_id,image_id,image_id,image_id] at k
    obtain ⟨e1,e2⟩ := k.same l
    exact ⟨a.left.number i p e1,a.right.number j q e2⟩
  have s := cross f l c (a.motions.2 ub) a.left a.right i j p q
  simp only [Ordered,ub,Bool.true_eq_false,false_or] at m n
  omega

theorem Grid.separated (a : Grid P d e D s t L M b g) :
    (layouts b D L M).Pairwise Distinct := by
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

end Grow.Saddle.Gauge

end Hex.Honey
