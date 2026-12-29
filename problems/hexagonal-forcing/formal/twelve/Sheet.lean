import SaddleFlip

/-! Apartness, the two pinning bounds and the transport tests suffice to prove injectivity of a full two-dimensional table. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def Distinct (E J : List Pt) := ¬Congruent E.toFinset J.toFinset

def Ordered (b : Bool) (x y : Panel) := b=false ∨ x.ix≤y.ix

def Allowed (b : Bool) (x y : Panel) : Bool :=
  (!b || decide (x.ix≤y.ix)) && clearPair x y

structure Sheet (D : List Pt) (s t : Seat) (L M : List Panel) (b : Bool) : Prop where
  data : Center D s t
  left : Shelf D s L
  right : Shelf D t M
  exactMoves : ∃ g, UniqueTurns D s t b g ∧ (b=true → Exchange D s t L M g)

theorem allowed (a : Allowed b x y=true) : Ordered b x y ∧ clearPair x y=true := by
  simpa only [Allowed,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Ordered] using a

theorem Sheet.moves (a : Sheet D s t L M b) : CanSwap b D L M := by
  obtain ⟨g,_,h⟩ := a.exactMoves
  exact fun k => ⟨g,(h k).centre,(h k).left,(h k).right⟩

theorem Sheet.unique (a : Sheet D s t L M b)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ M)
    (u : Allowed b x y=true) (v : Allowed b z r=true)
    (h : Congruent (D++x.cells++y.cells).toFinset (D++z.cells++r.cells).toFinset) :
    x.ix=z.ix ∧ y.ix=r.ix := by
  obtain ⟨g,e⟩ := Congruent.pose_iff.mp h
  obtain ⟨m,w⟩ := allowed u
  obtain ⟨n,d⟩ := allowed v
  have f := a.data.draw a.left a.right i j w
  have l := a.data.draw a.left a.right p q d
  obtain ⟨k,only,rvs⟩ := a.exactMoves
  rcases only g (f.reroot l e) (l.pair (f.carry l e)) with eq|⟨ub,rfl⟩
  · obtain ⟨e1,e2⟩ := same_badge f l e eq
    exact ⟨a.left.number i p e1,a.right.number j q e2⟩
  have s := cross_badge f l e (rvs ub) a.left a.right i j p q
  simp only [Ordered,ub,Bool.true_eq_false,false_or] at m n
  omega

theorem Sheet.separated (a : Sheet D s t L M b) :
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

end Saddle
end Grow
end Hex.Honey
