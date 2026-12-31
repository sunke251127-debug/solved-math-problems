import TrioRoute
import TrioPrice
import Tails2
import TailsW

/-! The five-cell tip goes into the centre first. This leaves only a directed two-arm assembly problem. All three sockets remain marked. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Trio
variable {H : List Pt} {Z V : Stock} {s t u : Seat}
  {D : World} {i : D.Area} {x y z : D.Gate} {b : Bool} {F : Chart b}

def Attached (D : World) (i : D.Area) (x y z : D.Gate) : Prop :=
  ∃ X Y W, D.A=D.clip i ∪ W ∪ Y ∪ X ∧ D.FaceSide i x addW X ∧
    D.FaceSide i y add6 Y ∧ D.FaceSide i z add2 W ∧ Apart W X ∧ Apart W Y ∧ Apart Y X

def Balcony (Z : Stock) (H : List Pt) (v : Seats) : Prop :=
  ∀ W ∈ add2, Apart (H.toFinset \ (Seat.cap v.2.2).toFinset) (turned v.2.2 W).toFinset →
    JoinsAt Z (H++turned v.2.2 W) v.2.1 v.1 add6 addW

theorem Attached.showcase (a : Attached D i x y z)
    (e : D.clip i=H.toFinset.image F.f)
    (p : D.Display i x F s) (q : D.Display i y F t) (r : D.Display i z F u)
    (h : Balcony Z H (s,t,u)) : Within Z D.A := by
  obtain ⟨X,Y,W,y,l,m,w,d,g,f⟩ := a
  obtain ⟨L,i,c,r₁⟩ := take_arm l e p
  obtain ⟨M,j,b,r₂⟩ := take_arm m e q
  obtain ⟨N,k,t,r₃⟩ := take_arm w e r
  rw [r₃,r₁] at d
  rw [r₃,r₂] at g
  rw [r₂,r₁] at f
  obtain ⟨B,v,z⟩ := h N k t M j
    (by rw [List.toFinset_append];exact left_more b (Apart.back F g))
    L i (by rw [List.toFinset_append];exact left_more c (Apart.back F d)) (Apart.back F f)
  rw [List.toFinset_append] at z
  exact ⟨B,v,z.trans ⟨_,F,by rw [y,e,r₁,r₂,r₃];simp only [image_union]⟩⟩

theorem Balcony.mono {v : Seats} (h : Balcony Z H v) (e : ∀ X ∈ Z, X ∈ V) :
    Balcony V H v :=
  fun _ i p => (h _ i p).mono e

end Grow.Saddle.Gauge.Reef
end Hex.Honey
