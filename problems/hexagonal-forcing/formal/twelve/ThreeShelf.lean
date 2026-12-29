import ThreeStamp

/-! The catalogue of single leaves carries the same two small separating keys as the longer arm. -/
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

variable {W F C G H : Finset Pt} {a e : Trio} {I J' : List Trio} {P : List Pose}


structure SmallShelf (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  board : Board D s 3 22 L
  screen : Accepts D s add6 L
  positions : (L.map Panel.ix).Nodup
  keys : (L.map line).Nodup

theorem SmallShelf.number (q : SmallShelf D s L) (i : x ∈ L) (j : y ∈ L)
    (e : x.cells.toFinset=y.cells.toFinset) : x.ix=y.ix := by
  have r := congrArg (fun U : Finset Pt => ∑ p ∈ U, value p) e
  dsimp only at r
  rw [List.sum_toFinset _ (q.board.basic _ i).2.1,
      List.sum_toFinset _ (q.board.basic _ j).2.1] at r
  exact congrArg Panel.ix (identify q.keys i j r)

def ok3 (x y z : Panel) : Bool := clearPair x y && clearPair x z && clearPair y z

theorem ok3_iff : ok3 x y z = true ↔
    clearPair x y=true ∧ clearPair x z=true ∧ clearPair y z=true := by
  simp only [ok3,Bool.and_eq_true,and_assoc]

def join3 (D : List Pt) (x y z : Panel) := D++x.cells++y.cells++z.cells

structure ThreeSheet (D : List Pt) (a : Trio) (L M N : List Panel) : Prop where
  base : Optimal D.toFinset 3
  price : ForkPriceCore D.toFinset (cap a.1) (cap a.2.1) (cap a.2.2)
    (tint a.1.2) (tint a.2.1.2) (tint a.2.2.2)
  far : SolidOn D.toFinset (cap a.1)
  near : SolidOn D.toFinset (cap a.2.1)
  last : SolidOn D.toFinset (cap a.2.2)
  first : Shelf D a.1 L
  second : SmallShelf D a.2.1 M
  third : SmallShelf D a.2.2 N

theorem ThreeSheet.draw (c : ThreeSheet D a L M N)
    (i : x ∈ L) (j : y ∈ M) (k : z ∈ N) (m : ok3 x y z=true) :
    TriMark (join3 D x y z).toFinset D a x.cells.toFinset y.cells.toFinset z.cells.toFinset := by
  obtain ⟨u,v,d⟩ := ok3_iff.mp m
  have p := c.first.board
  have q := c.second.board
  have h := c.third.board
  have r := apart_of_clear (p.basic _ i).1 (q.basic _ j).1 u
  have f := apart_of_clear (p.basic _ i).1 (h.basic _ k).1 v
  have t := apart_of_clear (q.basic _ j).1 (h.basic _ k).1 d
  rw [join3,List.toFinset_append,List.toFinset_append,List.toFinset_append]
  refine ⟨c.price.anchor (p.fit _ i) (q.fit _ j) (h.fit _ k) (p.far i) (q.far j)
    (h.far k) r f t c.far c.near c.last c.base (p.len i) (q.len j) (h.len k),rfl,
    petal_three rfl r f (p.free i) (p.far i) (p.len i) (by decide),
    petal_three ?_ r.symm t (q.free j) (q.far j) (q.len j) (by decide),
    petal_three ?_ f.symm t.symm (h.free k) (h.far k) (h.len k) (by decide)⟩
  · rw [union_right_comm D.toFinset x.cells.toFinset y.cells.toFinset]
  rw [union_right_comm (D.toFinset ∪ x.cells.toFinset) y.cells.toFinset z.cells.toFinset,
    union_right_comm D.toFinset x.cells.toFinset z.cells.toFinset]

theorem ThreeSheet.unique {x' y' z' : Panel} (c : ThreeSheet D a L M N)
    (h : AllTurns D P) (test : TrioTest P a)
    (i : x ∈ L) (j : y ∈ M) (k : z ∈ N) (m : ok3 x y z=true)
    (i' : x' ∈ L) (j' : y' ∈ M) (k' : z' ∈ N) (m' : ok3 x' y' z'=true)
    (e : Congruent (join3 D x y z).toFinset (join3 D x' y' z').toFinset) :
    x.ix=x'.ix ∧ y.ix=y'.ix ∧ z.ix=z'.ix := by
  have u := c.draw i j k m
  have v := c.draw i' j' k' m'
  rw [ThreeBadge.fixed u v h test e] at v
  obtain ⟨p,q,r⟩ := ThreeBadge.equal u v c.price.sw c.price.se c.price.we
  exact ⟨c.first.number i i' p,c.second.number j j' q,c.third.number k k' r⟩

end Saddle
end Grow
end Hex.Honey
