import DuoPlace
import FrameReady

/-! A limb with a four-cell terminal extending the two-cell socket. The certificate is valid in every matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

def WideSocket (P : Patch) (S : Finset Pt) (b : Bool) :=
  ∃ Y, S ⊆ Y ∧ SideEnd P Y b

def WitnessSocket (S X : Finset Pt) (b : Bool) :=
  ∃ P : Patch, P.C=areaOf (S ∪ X) ∧ Perfect P ∧ WideSocket P S b

def WideLimb (S X : Finset Pt) (b : Bool) (l : ℕ) :=
  Limb S X b l ∧ ∀ P : Patch, P.C=areaOf (S ∪ X) → Perfect P → WideSocket P S b

theorem WitnessSocket.carry (h : WitnessSocket S X b) (F : Chart c)
    (Q : Patch) (e : Q.C=areaOf (S.image F.f ∪ X.image F.f)) (n : Perfect Q) :
    WideSocket Q (S.image F.f) (recolour c b) := by
  obtain ⟨P,d,m,Y,s,y⟩ := h
  rw [← image_union] at e
  exact ⟨_,image_mono _ s,F.side_map d e m n y⟩

theorem wide_turn {L : List Pt} (s : Seat) (l : Limb basePair.toFinset L.toFinset true k)
    (h : WitnessSocket basePair.toFinset L.toFinset true) :
    WideLimb (Seat.cap s).toFinset (turned s L).toFinset (tint s.2) k := by
  refine ⟨l.turn s,?_⟩
  have u := h.carry s.pose.chart
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [e,g] at u
  exact u

theorem OverlapAt.incoming (a : OverlapAt P Q U) (z : Permits P U b)
    (e : Q.C=areaOf X) (s : U ⊆ verts Y) (y : SideEnd Q Y b) :
    SideEnd (overlay P Q U) Y b := by
  refine ⟨y.size,fun p h => .inr (y.sub p h),fun f m => y.same f (a.legal.mp m).2,?_⟩
  intro f m g t w
  obtain ⟨i,j⟩ := a.legal.mp m
  refine a.legal.mpr ⟨z f i g ?_ (fun v h => w v (s h)),
    y.reset f j g (fun _ r => t _ (live_union.mpr (.inr r))) w⟩
  intro v h u
  refine t v (live_union.mpr (.inl h)) fun d => u ((a.common v).mp ⟨h,?_⟩)
  rw [e,← live_repr]
  exact verts_mono (show Y ⊆ X from fun p r => by have := y.sub p r;rwa [e] at this) d

end Hex.Honey
