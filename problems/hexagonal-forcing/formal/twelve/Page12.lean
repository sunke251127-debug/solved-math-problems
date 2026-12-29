import Ledger12

/-! One page for each base tile. The pair tests, the assembly theorem and the diagonal counts all use the same list of matrices. -/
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


structure Page where
  base : List Pt
  stock : Stock
  score : Tally

structure Good (P : Page) : Prop where
  center : P.base ∈ bests4
  anchor : ∀ E ∈ P.stock, Anchor8 E.toFinset P.base.toFinset
  separate : P.stock.Pairwise Distinct
  stats : Measured P.stock P.score

def page (D : List Pt) (H : List Part) : Page :=
  ⟨D,H.flatMap Part.stock,total (H.map Part.score)⟩

theorem good_page {G : List Pose} {H : List Part}
    (m : D ∈ bests4) (v : ∀ p ∈ H, Verified D p)
    (a : AllTurns D G) (e : (H.map Part.seats).Pairwise (Split G)) : Good (page D H) := by
  refine ⟨m,?_,separated_parts v a e,total_stats _ _ _ (fun _ i => (v _ i).stats)⟩
  intro E h
  obtain ⟨p,y,l⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,g⟩ := (v p y).marks E l
  exact g.anchor

theorem best4_fixed (u : D ∈ bests4) (v : E ∈ bests4) (e : Congruent D.toFinset E.toFinset) :
    D=E := by
  obtain ⟨i,rfl⟩ := List.get_of_mem u
  obtain ⟨j,rfl⟩ := List.get_of_mem v
  have f := (catalogue4.2.2 _).mp (catalogue4.2.1 _ (List.get_mem _ j))
  exact congrArg _ (f.unique e (Congruent.refl _))

variable {W : List Page} {P Q : Page}

theorem Good.rigid (a : Good P) (b : Good Q) (x : E ∈ P.stock) (y : J ∈ Q.stock)
    (c : Congruent E.toFinset J.toFinset) : P.base=Q.base := by
  obtain ⟨r,F,u⟩ := c
  exact best4_fixed a.center b.center ⟨r,F,(a.anchor E x).move (b.anchor J y) u⟩

theorem all_separate (w : ∀ p ∈ W, Good p) (z : (W.map Page.base).Nodup) :
    (W.flatMap Page.stock).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (w p i).separate,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp z)
  exact fun i j m E x J y h => m ((w _ i).rigid (w _ j) x y h)

theorem extend_page {C : List Seat} (r : P ∈ W) (d : TwoSeats D C addW P.stock) :
    TwoSeats D C addW (W.flatMap Page.stock) := by
  intro s x t y ne
  obtain ⟨u,v,g,w,h,k,e⟩ := d s x t y ne
  exact ⟨u,v,g,w,h,k,e.mono fun _ b => List.mem_flatMap.mpr ⟨_,r,b⟩⟩

end Saddle
end Grow
end Hex.Honey
