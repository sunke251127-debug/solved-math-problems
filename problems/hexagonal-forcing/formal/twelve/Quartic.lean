import Phase

/-! Coordinates in Z[z], z^2=z-1. A centred fourth moment
transforms by a 120-degree turn (or the inverse turn). The product
of its three axial coordinates detects a change of orientation. -/
namespace Hex.Honey
namespace Quartic
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def sq (p : Pt) : Pt := (p.1*p.1-p.2*p.2,p.2*(2*p.1+p.2))

def mul (p q : Pt) : Pt :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1+p.2*q.2)

def fourth (p : Pt) := sq (sq p)

def light (p : Pt) := p.1*p.1+p.1*p.2+p.2*p.2

def hand (p : Pt) := p.1*p.2*(p.1+p.2)

def change (i : I) : I :=
  match i.val with
  | 0 | 3 => 0
  | 1 | 4 => 4
  | _ => 2

def reflect (b : Bool) (p : Pt) := if b then (-p.2,-p.1) else p

def action (g : Pose) : Pt →+ Pt where
  toFun p := Chart.rot (change g.turn) (reflect g.mirror p)
  map_zero' := by
    rw [show reflect g.mirror 0=0 by cases g.mirror <;> rfl]
    exact (by decide +kernel : ∀ i : I, Chart.rot i 0=0) _
  map_add' p q := by
    rw [← Chart.rot_plus]
    congr 1
    ext <;> cases g.mirror <;> simp [reflect,add_comm]

theorem possible (i : I) : change i=0 ∨ change i=2 ∨ change i=4 :=
  (by decide +kernel : ∀ j : I, change j=0 ∨ change j=2 ∨ change j=4) i

theorem turning (i : I) (p : Pt) :
    fourth (Chart.rot i p)=Chart.rot (change i) (fourth p) := by
  rcases (by decide +kernel : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply Prod.ext <;> simp [fourth,sq,Chart.rot,change] <;> ring

theorem moved (g : Pose) (p : Pt) : fourth (g.linearPart p)=action g (fourth p) := by
  have m : g.linearPart p=Chart.rot g.turn (if g.mirror then (p.2,p.1) else p) := by
    change g.map p-g.map 0=_
    simp only [Pose.map,add_sub_add_left_eq_sub]
    have a : (if g.mirror then ((0:Pt).2,(0:Pt).1) else (0:Pt))=0 := by cases g.mirror <;> rfl
    rw [a,show Chart.rot g.turn 0=0 from (by decide +kernel : ∀ i : I, Chart.rot i 0=0) _,sub_zero]
  rw [m,turning]
  change _=Chart.rot (change g.turn) (reflect g.mirror (fourth p))
  congr 1
  cases g.mirror
  · rfl
  apply Prod.ext <;> simp [fourth,sq,reflect] <;> ring

theorem oriented (g : Pose) (p : Pt) :
    light (action g p)=light p ∧
    hand (action g p)=(if g.mirror then -hand p else hand p) := by
  change light (Chart.rot (change g.turn) (reflect g.mirror p))=light p ∧
    hand (Chart.rot (change g.turn) (reflect g.mirror p))=_
  rcases possible g.turn with h|h|h <;> rw [h] <;> cases g.mirror <;>
    constructor <;> simp [Chart.rot,reflect,light,hand] <;> ring

def moment (A : Finset Pt) := ∑ p ∈ A, fourth (baryVector A p)

theorem pose (g : Pose) (A : Finset Pt) :
    moment (A.image g.map)=action g (moment A) := by
  unfold moment
  rw [sum_image g.injective.injOn]
  simp only [Pose.bary,moved,← map_sum]

theorem obstructs_flip {A : Finset Pt} {g : Pose} (fix : A.image g.map=A)
    (m : g.mirror=true) : hand (moment A)=0 := by
  have h := (oriented g (moment A)).2
  rw [← pose,fix,m,if_pos rfl] at h
  omega

theorem obstructs_turn {A : Finset Pt} {g : Pose} (fix : A.image g.map=A)
    (m : g.mirror=false) (ne : moment A ≠ 0) : g.turn=0 ∨ g.turn=3 := by
  have h := (pose g A).symm
  rw [fix] at h
  change Chart.rot (change g.turn) (reflect g.mirror (moment A))=moment A at h
  rw [m,show reflect false (moment A)=moment A from rfl] at h
  rcases (by decide +kernel : ∀ i : I, i=0 ∨ i=3 ∨ change i=2 ∨ change i=4) g.turn with
    b|b|b|b
  · exact .inl b
  · exact .inr b
  all_goals
    exfalso
    apply ne
    rw [b] at h
    simp [Chart.rot,Prod.ext_iff] at h
    ext <;> simp <;> omega

end Quartic

theorem Congruent.fourth {A B : Finset Pt} (h : Congruent A B) :
    Quartic.light (Quartic.moment A)=Quartic.light (Quartic.moment B) := by
  obtain ⟨g,rfl⟩ := pose_iff.mp h
  rw [Quartic.pose,(Quartic.oriented g _).1]
end Hex.Honey
