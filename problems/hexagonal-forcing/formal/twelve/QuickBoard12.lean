import CleanMask
import DilateMask
import OuterShelf12

/-! Assemble both inclusions of the halo certificate and test separation in one mask comparison per arm. -/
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


def completePanel (z n : ℕ) (x : Panel) : Bool :=
  let r := freshPaint x.cells
  r.2 && (x.marks == r.1) && (x.halo == expand x.marks) &&
    (x.cells.all fun p => decide (-15≤p.1 ∧ p.1<31 ∧ -23≤p.2)) &&
    (x.cells.length == n) && ((z &&& x.halo) == 0)

def allPanels (D : List Pt) (s : Seat) (n : ℕ) (L : List Panel) :=
  L.all (completePanel (paint (without D (Seat.cap s))) n)

theorem completePanel_ok (w : completePanel (paint (without D (Seat.cap s))) n x=true) :
    x.facts D s n ∧ haloOnly x ∧ marksOnly x := by
  simp only [completePanel,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at w
  obtain ⟨⟨⟨⟨⟨i,a⟩,b⟩,m⟩,e⟩,u⟩ := w
  rw [fresh_eq] at a
  have t : x.halo=paint (x.cells.flatMap stencil) :=
    b.trans (by rw [a,halo_eq _ m])
  have d := paint_ok a t
  refine ⟨⟨d,fresh_only i,e,mask_space u d⟩,⟨t,?_⟩,a,?_⟩
  · intro p v
    obtain ⟨q,j,f⟩ := List.mem_flatMap.mp v
    exact margin_halo (m _ j) f
  exact fun p h => margin_halo (m _ h) (List.mem_cons_self ..)

theorem allPanels_right (h : allPanels D s n L=true)
    (p : DeepPins s k L) : DeepBoard D s k n L ∧ HalosOnly L := by
  have w (x) (m : x ∈ L) := completePanel_ok (D:=D) (s:=s) (n:=n)
    (List.all_eq_true.mp h x m)
  exact ⟨⟨fun x i => (w x i).1,p⟩, fun x i => (w x i).2.1⟩

theorem allPanels_left (h : allPanels D s n L=true)
    (p : DeepPins s k L) : DeepBoard D s k n L ∧ MarksOnly L := by
  have w (x) (m : x ∈ L) := completePanel_ok (D:=D) (s:=s) (n:=n)
    (List.all_eq_true.mp h x m)
  exact ⟨⟨fun x i => (w x i).1,p⟩, fun x i => (w x i).2.2⟩

end Saddle
end Grow
end Hex.Honey
