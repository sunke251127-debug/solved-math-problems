import MarkFrame
import PanelFit

/-! Read the colour of a displayed socket directly from its two
neighbours. Both orders of the two neighbours are allowed. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 1800000

variable {c : Bool} {F : Chart c} {s q : Seat}

theorem ordered_rays {p : Pt} {i j : I}
    (e : ({p+dir i,p+dir (i+1)} : Finset Pt)={p+dir j,p+dir (j+1)}) : i=j := by
  have h : ({dir i,dir (i+1)} : Finset Pt)={dir j,dir (j+1)} := by
    apply image_injective (show Function.Injective (p+·) from fun _ _ x => add_left_cancel x)
    rw [image_insert,image_singleton,image_insert,image_singleton]
    exact e
  exact (by decide +kernel : ∀ i j : I,
    ({dir i,dir (i+1)} : Finset Pt)={dir j,dir (j+1)} → i=j) _ _ h

theorem shown_hue (a : (D.sector j).Compact) (b : D.Display j t F s) :
    tint (F.a s.2)=(!D.hue t.val) := by
  obtain ⟨y,z⟩ := (D.sector j).tag_eq.mp b.1
  obtain ⟨i,r,h⟩ := (D.sector j).sight_dir a y z
  have g := b.2.symm.trans r
  rw [Seat.cap_set,image_insert,image_singleton,Seat.lo,Seat.hi,← F.move,← F.move] at g
  suffices e : F.a s.2=i by rw [e]; exact h
  apply ordered_rays (p:=F.f s.1)
  rcases F.angle s.2 with ⟨x,w⟩|⟨x,w⟩
  · rwa [x,w] at g
  rwa [x,w,pair_comm] at g

theorem shown_opposite (a : (D.sector j).Compact) (b : D.Display j t F s)
    (w : D.Display j u F q) (n : D.hue t.val ≠ D.hue u.val) : tint s.2 ≠ tint q.2 := by
  intro x
  have h := D.shown_hue a b
  rw [F.shade,x,← F.shade,D.shown_hue a w] at h
  exact n ((by decide : ∀ a b : Bool, (!b)=(!a) → a=b) _ _ h)

end Hex.Honey.World
