import RowStats

/-! The classified rows cover all fitting choices, including the discarded half of a symmetric matrix. -/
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


theorem Charted.within
    (v : Charted b L M n k) (e : CanSwap b D L M)
    (a : Here D L M A) : Within (layouts b D L M) A := by
  have put (x) (m : x ∈ L) (y) (n : y ∈ M) (c : b=false ∨ x.ix≤y.ix)
      (u : Apart x.cells.toFinset y.cells.toFinset)
      (h : Congruent (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) A) :
      Within (layouts b D L M) A :=
    ⟨_,in_layout.mpr ⟨x,m,y,n,c,v.exact x m y n u,rfl⟩,by
      rw [List.toFinset_append,List.toFinset_append];exact h⟩
  obtain ⟨x,m,y,n,u,h⟩ := a
  by_cases bb : b=false ∨ x.ix≤y.ix
  · exact put _ m _ n bb u h
  obtain ⟨g,s,p,q⟩ := e (Bool.eq_true_of_not_eq_false (fun l => bb (.inl l)))
  obtain ⟨y',n',d,r⟩ := p _ m
  obtain ⟨x',m',f,t⟩ := q _ n
  have map {X Y : List Pt} (g : Pose) (z : same (X.map g.map) Y=true) : X.toFinset.image g.map=Y.toFinset := by
    rw [← map_list]
    exact same_iff.mp z
  have i := map g r
  have j := map g t
  refine put _ m' _ n' (.inr (by rw [← d,← f];omega)) ?_
    (Congruent.trans (Congruent.symm (Congruent.pose_iff.mpr ⟨g,?_⟩)) h)
  · rw [← i,← j]
    exact forward_far g u.symm
  rw [image_union,image_union,i,j,map g s,union_assoc,union_assoc,
    union_comm x'.cells.toFinset y'.cells.toFinset]


theorem Charted.join (m : Charted b L M n k) (q : Sheet D s t L M b) :
    JoinsAt (layouts b D L M) D s t addW addW := by
  intro X i u Y j p a
  obtain ⟨x,h,d⟩ := q.left.screen _ i u
  obtain ⟨y,r,c⟩ := q.right.screen _ j p
  apply m.within q.moves
  exact ⟨x,h,y,r,by rw [d,c];exact a,by rw [d,c];exact Congruent.refl _⟩

theorem Charted.measure (m : Charted b L M n k)
    (q : MotionRule D s t L M b g) (a : Center D s t) (l : Shelf D s L) (d : Shelf D t M) :
    Measured (layouts b D L M) (tally n k g) := by
  refine ⟨(rows_length _ _ _ _).trans m.rows,?_⟩
  intro f
  rw [f.of_tally,← m.fixed]
  apply number_chosen
  intro x i y j z
  apply Bool.eq_iff_iff.mpr
  rw [chosen,decide_eq_true_eq,Bool.and_eq_true]
  exact q.satisfies a l d i j (allowed z).2 f.flag f.off

end Saddle
end Grow
end Hex.Honey
