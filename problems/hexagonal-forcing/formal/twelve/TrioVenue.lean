import NinthSides
import TwoMarks
import Tails6

/-! A single chart suffices for all three incoming panels, including a distinguished panel from a different stock. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio

variable {H : List Pt} {S T Z V : Stock} {s t u : Seat}
  {A X Y : Finset Pt} {D : World} {i : D.Area} {x y z : D.Gate} {b : Bool} {F : Chart b}

abbrev Seats := Seat × Seat × Seat

def Gallery (S Z : Stock) (H : List Pt) (v : Seats) : Prop :=
  ∀ X ∈ S, Apart (H.toFinset \ (Seat.cap v.1).toFinset) (turned v.1 X).toFinset →
  ∀ Y ∈ add6, Apart (H.toFinset \ (Seat.cap v.2.1).toFinset) (turned v.2.1 Y).toFinset →
  ∀ W ∈ add6, Apart (H.toFinset \ (Seat.cap v.2.2).toFinset) (turned v.2.2 W).toFinset →
    Apart (turned v.1 X).toFinset (turned v.2.1 Y).toFinset →
    Apart (turned v.1 X).toFinset (turned v.2.2 W).toFinset →
    Apart (turned v.2.1 Y).toFinset (turned v.2.2 W).toFinset →
    Within Z (H.toFinset ∪ (turned v.1 X).toFinset ∪ (turned v.2.1 Y).toFinset ∪
      (turned v.2.2 W).toFinset)

theorem Gallery.mono {v : Seats} (h : Gallery S Z H v) (e : ∀ X ∈ Z, X ∈ V) : Gallery S V H v := by
  intro X m p Y n q W l r a b c
  obtain ⟨B,i,j⟩ := h X m p Y n q W l r a b c
  exact ⟨B,e _ i,j⟩

def Arrangement (D : World) (i : D.Area) (x y z : D.Gate) (S : Stock) : Prop :=
  ∃ X Y W, D.A=D.clip i ∪ X ∪ Y ∪ W ∧ D.FaceSide i x S X ∧
    D.FaceSide i y add6 Y ∧ D.FaceSide i z add6 W ∧ Apart X Y ∧ Apart X W ∧ Apart Y W

theorem Arrangement.last (a : Arrangement D i x y z S) : Arrangement D i x z y S := by
  obtain ⟨X,Y,W,e,l,m,r,h,p,q⟩ := a
  exact ⟨X,W,Y,e.trans (union_right_comm _ _ _),l,r,m,p,h,q.symm⟩

theorem Arrangement.first (a : Arrangement D i x y z add6) :
    Arrangement D i y x z add6 := by
  obtain ⟨X,Y,W,e,l,m,r,h,p,q⟩ := a
  rw [union_right_comm (D.clip i)] at e
  exact ⟨Y,X,W,e,m,l,r,h.symm,q,p⟩

theorem take_arm (p : D.FaceSide i x S X) (e : D.clip i=H.toFinset.image F.f)
    (g : D.Display i x F s) :
    ∃ U ∈ S, Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s U).toFinset ∧
        X=(turned s U).toFinset.image F.f := by
  obtain ⟨U,h,w⟩ := p.2 g
  refine ⟨U,h,?_,w⟩
  apply Apart.back F
  rw [image_sdiff _ _ F.inj,← e,← g.2,← w]
  exact p.1

theorem Arrangement.showcase (a : Arrangement D i x y z S)
    (e : D.clip i=H.toFinset.image F.f)
    (p : D.Display i x F s) (q : D.Display i y F t) (r : D.Display i z F u)
    (h : Gallery S Z H (s,t,u)) : Within Z D.A := by
  obtain ⟨X,Y,W,y,l,m,w,d,g,f⟩ := a
  obtain ⟨L,i,c,r₁⟩ := take_arm l e p
  obtain ⟨M,j,b,r₂⟩ := take_arm m e q
  obtain ⟨N,k,t,r₃⟩ := take_arm w e r
  rw [r₁,r₂] at d
  rw [r₁,r₃] at g
  rw [r₂,r₃] at f
  obtain ⟨B,v,z⟩ := h L i c M j b N k t (Apart.back F d) (Apart.back F g) (Apart.back F f)
  exact ⟨B,v,z.trans ⟨_,F,by rw [y,e,r₁,r₂,r₃]; simp only [image_union]⟩⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
