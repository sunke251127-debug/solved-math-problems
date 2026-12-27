import BoundState

/-! Conditional counts for two-cap gluing, preserved under any chart. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
variable {A D S T X Y : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V} {F G : State → Prop}

structure ArmCap (S X : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  quiet : Ceiling (S ∪ X) (CapValue S b) (7*2^k)
  loud : Ceiling (S ∪ X) (CapValue S (!b)) (2^k)

structure PostCap (A S T : Finset Pt) (b c : Bool) : Prop where
  qq : Ceiling A (fun f => CapValue S b f ∧ CapValue T c f) 8
  ql : Ceiling A (fun f => CapValue S b f ∧ CapValue T (!c) f) 2
  lq : Ceiling A (fun f => CapValue S (!b) f ∧ CapValue T c f) 2
  ll : Ceiling A (fun f => CapValue S (!b) f ∧ CapValue T (!c) f) 0

theorem Ceiling.transport (a : Ceiling A (CapValue S b) k) (E : Chart c) :
    Ceiling (A.image E.f) (CapValue (S.image E.f) (recolour c b)) k := by
  intro Q q m
  have pm : HasPerfect (A.image E.f) := by
    rcases Q with ⟨Y,N⟩
    change Y=_ at q
    subst Y
    exact ⟨N,m⟩
  have h := E.inverse.perfect pm
  rw [E.unimage] at h
  obtain ⟨M,t⟩ := h
  let P : Patch := ⟨areaOf A,M⟩
  have p : P.C=areaOf A := rfl
  obtain ⟨L,z,w⟩ := a p t
  refine ⟨L.image E.inverse.pullState,card_image_le.trans z,?_⟩
  intro f l v
  have o : CapValue S b (E.pullState f) := by
    intro i e
    unfold CapValue at v
    rw [← E.verts_image] at v
    rw [Chart.pullState,v _ (mem_image_of_mem _ e),recolour_twice]
  obtain ⟨g,i,j⟩ := w _ (E.legal_pull p q t m l) o
  refine ⟨_,mem_image_of_mem _ i,?_⟩
  intro x y
  have r : P.C=areaOf (((A.image E.f).image E.inverse.f)) := by rw [E.unimage]
  rw [Chart.pullState,j _ ((E.inverse.live_image q r).mpr y),Chart.pullState,
    E.repoint,recolour_twice]

theorem ArmCap.move (a : ArmCap S X b k) (E : Chart c) :
    ArmCap (S.image E.f) (X.image E.f) (recolour c b) k := by
  constructor <;> rw [← image_union]
  · exact a.quiet.transport E
  rw [show (!recolour c b)=recolour c (!b) by cases b <;> cases c <;> rfl]
  exact a.loud.transport E

open Grow
theorem ArmCap.turn {L : List Pt} (s : Seat) (h : ArmCap basePair.toFinset L.toFinset true k) :
    ArmCap (Seat.cap s).toFinset (turned s L).toFinset (tint s.2) k := by
  have u := h.move s.pose.chart
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
