import FrameCover
import FrameSound

/-! Use tail lists to account for both wings. No geometric or
matching hypothesis from a candidate representative is needed. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

variable {S T Z : Stock}

def JoinsAt (Z : Stock) (H : List Pt) (s t : Seat) (S T : Stock) :=
  ∀ X ∈ S, Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset →
  ∀ Y ∈ T, Apart (H.toFinset \ (Seat.cap t).toFinset) (turned t Y).toFinset →
    Apart (turned s X).toFinset (turned t Y).toFinset →
    Within Z (H.toFinset ∪ (turned s X).toFinset ∪ (turned t Y).toFinset)

theorem JoinsAt.of_matrix (l : Accepts H s S L) (r : Accepts H t T R)
    {D : List (List (ℕ × ℕ))} (v : certified L R D=true) (e : CanSwap w H L R) :
    JoinsAt (layouts w H L R) H s t S T := by
  intro X i u Y j p a
  obtain ⟨x,m,b⟩ := l _ i u
  obtain ⟨y,n,c⟩ := r _ j p
  apply within_layout v e
  exact ⟨x,m,y,n,by rw [b,c];exact a,by rw [b,c];exact Congruent.refl _⟩

theorem JoinsAt.mono {Q : Stock} (a : JoinsAt Z H s t S T)
    (u : ∀ B ∈ Z, B ∈ Q) : JoinsAt Q H s t S T := by
  intro X i x Y j y b
  obtain ⟨C,r,d⟩ := a _ i x _ j y b
  exact ⟨C,u C r,d⟩

end Hex.Honey.Grow

namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {c : Bool} {F : Chart c}
    {s v : Seat} {H : List Pt} {P Q S T Z : Stock}

theorem fork_in_frame (a : D.Trim t) (b : D.Trim u)
    (x : D.JoinAt j i t) (y : D.JoinAt j r u) (ne : t ≠ u)
    (g : D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u)
    (br : D.BranchList i t S) (bs : D.BranchList r u T)
    (l : TailList S P) (w : TailList T Q)
    (e : D.clip j=H.toFinset.image F.f) (p : D.Display j t F s) (q : D.Display j u F v)
    (f : JoinsAt Z H s v P Q) : Within Z D.A := by
  obtain ⟨X,m,z⟩ := D.wing_in_frame a x p br l
  obtain ⟨Y,n,h⟩ := D.wing_in_frame b y q bs w
  have dx : Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← p.2,← z]
    exact D.wing_far x.sep x.near x.parent
  have dy : Apart (H.toFinset \ (Seat.cap v).toFinset) (turned v Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← q.2,← h]
    exact D.wing_far y.sep y.near y.parent
  have apart := D.wings_apart j x.own y.own ne
  rw [z,h] at apart
  obtain ⟨C,k,r⟩ := f _ m dx _ n dy (Apart.back F apart)
  exact ⟨C,k,r.trans ⟨c,F,by rw [g,e,z,h,image_union,image_union]⟩⟩

end Hex.Honey.World
