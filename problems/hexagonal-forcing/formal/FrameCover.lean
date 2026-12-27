import PanelRows

/-! When a symmetry of the central disk exchanges its marked ports,
only the triangle of indices i≤j is needed. A second check relates
all excluded pairs to collisions of actual cells. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

def mirrorSide (g : Pose) (L R : List Panel) :=
  ∀ x ∈ L, ∃ y ∈ R, x.ix=y.ix ∧ same (x.cells.map g.map) y.cells=true

def CanSwap (w : Bool) (H : List Pt) (L R : List Panel) :=
  w=true → ∃ g : Pose, same (H.map g.map) H=true ∧ mirrorSide g L R ∧ mirrorSide g R L

def Here (H : List Pt) (L R : List Panel) (A : Finset Pt) :=
  ∃ x ∈ L, ∃ y ∈ R, Apart x.cells.toFinset y.cells.toFinset ∧
    Congruent (H.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) A

theorem forward_far {A D : Finset Pt} (g : Pose) (h : Apart A D) :
    Apart (A.image g.map) (D.image g.map) := by
  rw [← funext g.action]
  intro p x q y
  obtain ⟨a,m,rfl⟩ := mem_image.mp x
  obtain ⟨b,n,rfl⟩ := mem_image.mp y
  exact fun t => h _ m _ n (t.imp (fun e => g.chart.inj e) g.chart.reflect)

theorem within_layout {D : List (List (ℕ × ℕ))} {A : Finset Pt}
    (v : certified L R D=true) (e : CanSwap w H L R)
    (a : Here H L R A) : Within (layouts w H L R) A := by
  have put (x) (m : x ∈ L) (y) (n : y ∈ R) (c : w=false ∨ x.ix≤y.ix)
      (u : Apart x.cells.toFinset y.cells.toFinset)
      (h : Congruent (H.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) A) :
      Within (layouts w H L R) A :=
    ⟨_,in_layout.mpr ⟨x,m,y,n,c,clear_of_apart v m n u,rfl⟩,by
      rw [List.toFinset_append,List.toFinset_append];exact h⟩
  obtain ⟨x,m,y,n,u,h⟩ := a
  by_cases b : w=false ∨ x.ix≤y.ix
  · exact put _ m _ n b u h
  obtain ⟨g,s,p,q⟩ := e (Bool.eq_true_of_not_eq_false (fun l => b (.inl l)))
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

end Hex.Honey.Grow
