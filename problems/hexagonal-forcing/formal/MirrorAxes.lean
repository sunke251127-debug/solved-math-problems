import PanelFit
import TwoLeaf
import Tails6

/-! Only the shorter end of a pair of indices needs to be
canonical under reflection in a second axis. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}


def half (L : List Panel) := L.filter fun x => decide (x.ix%2=0)

def flipPanel (g : Pose) (L : List Panel) :=
  ∀ x ∈ L, ∃ y ∈ L, (x.ix%2=1 → y.ix+1=x.ix) ∧ y.ix+1≥x.ix ∧
    same (x.cells.map g.map) y.cells=true

def SecondAxis (H : List Pt) (L R : List Panel) :=
  ∃ g : Pose, same (H.map g.map) H=true ∧ flipPanel g L ∧ flipPanel g R

theorem Board.half_list (b : Board H s k n L) : Board H s k n (half L) :=
  ⟨fun _ m => b.basic _ (List.mem_filter.mp m).1,fun _ m => b.fit _ (List.mem_filter.mp m).1⟩

theorem half_cover {D : List (List (ℕ × ℕ))} {A : Finset Pt}
    (a₁ : Board H s k n L) (a₂ : Board H t k n R)
    (v : certified L R D=true) (e : CanSwap true H L R)
    (z : SecondAxis H L R) (a : Here H L R A) : Within (layouts true H (half L) R) A := by
  obtain ⟨B,m,f⟩ := within_layout v e a
  obtain ⟨x,l,y,r,w,p,rfl⟩ := in_layout.mp m
  have o : x.ix ≤ y.ix := w.resolve_left (by decide)
  by_cases b : x.ix%2=0
  · exact ⟨_,in_layout.mpr ⟨x,List.mem_filter.mpr ⟨l,decide_eq_true b⟩,y,r,w,p,rfl⟩,f⟩
  obtain ⟨g,h,u,q⟩ := z
  obtain ⟨x',l',ix,_,c⟩ := u x l
  obtain ⟨y',r',_,iy,d⟩ := q y r
  have map {X Y : List Pt} (v : same (X.map g.map) Y=true) :
      X.toFinset.image g.map=Y.toFinset := by rw [← map_list];exact same_iff.mp v
  have ie := ix (by omega)
  have b' : x'.ix%2=0 := by omega
  have i := map c
  have j := map d
  have t : Apart x'.cells.toFinset y'.cells.toFinset := by
    rw [← i,← j]
    apply forward_far
    exact apart_of_clear (a₁.basic _ l).1 (a₂.basic _ r).1 p
  have ok := clear_of_apart v l' r' t
  refine ⟨_,in_layout.mpr ⟨x',List.mem_filter.mpr ⟨l',decide_eq_true b'⟩,y',r',
    .inr (by omega),ok,rfl⟩,
    Congruent.trans (Congruent.symm (Congruent.pose_iff.mpr ⟨g,?_⟩)) f⟩
  rw [List.toFinset_append,List.toFinset_append,List.toFinset_append,
    List.toFinset_append,image_union,image_union,i,j,map h]

def twinBase : List Pt := [(0,0),(1,0),(0,1),(-1,0),(0,-1)]

theorem JoinsAt.by_half {D : List (List (ℕ × ℕ))} {W : Stock}
    (l : Accepts H s W L) (r : Accepts H t W R)
    (b : Board H s k n L) (c : Board H t k n R)
    (v : certified L R D=true) (e : CanSwap true H L R) (z : SecondAxis H L R) :
    JoinsAt (layouts true H (half L) R) H s t W W := by
  intro X i u Y j p a
  obtain ⟨x,m,d⟩ := l _ i u
  obtain ⟨y,o,f⟩ := r _ j p
  apply half_cover b c v e z
  exact ⟨x,m,y,o,by rw [d,f];exact a,by rw [d,f];exact Congruent.refl _⟩

end Hex.Honey.Grow
