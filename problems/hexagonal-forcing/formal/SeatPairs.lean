import PairTurns
import ClipFields

/-! Pairs of distinct seats, including pairs of equal hue. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
variable {A : List Pt} {L : List Seat} {s t : Seat} {P Q Z Y : Stock}
variable {B : List (Seat × Seat)} {G : List Pose}

def SeatPairs (A : List Pt) (L : List Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
  ∃ q ∈ B, ∃ g ∈ G, aligned A A g=true ∧
    ((markFit q.1 s g=true ∧ markFit q.2 t g=true) ∨
     (markFit q.1 t g=true ∧ markFit q.2 s g=true))

def TwoSeats (A : List Pt) (L : List Seat) (P Z : Stock) :=
  ∀ s ∈ L, ∀ t ∈ L, s ≠ t →
  ∃ u v g, markFit u s g=true ∧ markFit v t g=true ∧ aligned A A g=true ∧
    JoinsAt Z A u v P P

theorem SeatPairs.use (h : SeatPairs A L B G)
    (f : ∀ q ∈ B, JoinsAt Z A q.1 q.2 P P) : TwoSeats A L P Z := by
  intro s a t b n
  obtain ⟨q,m,g,_,r,x⟩ := h _ a _ b n
  rcases x with ⟨p,l⟩|⟨p,l⟩
  · exact ⟨_,_,_,p,l,r,f q m⟩
  exact ⟨_,_,_,l,p,r,(f q m).reversed⟩

end Hex.Honey.Grow

namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {j : D.Area} {t u : D.Gate} {c : Bool} {F : Chart c} {s f : Seat}

theorem displayed_ne (d : D.Display j t F s) (e : D.Display j u F f) (n : t≠u) :
    s ≠ f := by
  rintro rfl
  obtain ⟨p,h⟩ : (Seat.cap s).toFinset.Nonempty := by simp [Seat.cap]
  have w : Honey.corner (F.f p) 0 ∈ verts ((Seat.cap s).toFinset.image F.f) :=
    mem_verts.mpr ⟨_,mem_image_of_mem _ h,mem_corners.mpr ⟨_,rfl⟩⟩
  exact n (Subtype.ext ((D.eye_value (i:=j) (t:=t) (d.2.symm ▸ w)).symm.trans
    (D.eye_value (i:=j) (t:=u) (e.2.symm ▸ w))))

end Hex.Honey.World
