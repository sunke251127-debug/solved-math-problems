import AxisMotion
import SixthTurn

/-! For a nonempty finite patch an orientation occurs at most once. The reversing orientations form either an empty set or a copy of the direct ones. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

noncomputable def angles (A : Finset Pt) (b : Bool) : Finset I :=
  univ.filter fun i => ∃ g : Pose, g.mirror=b ∧ g.turn=i ∧ A=A.image g.map

theorem angle_iff : i ∈ angles A b ↔ ∃ g : Pose, g.mirror=b ∧ g.turn=i ∧ A=A.image g.map := by
  simp [angles]

theorem exists_iff : (angles A b).Nonempty ↔ ParityMotion b A A := by
  constructor
  · rintro ⟨i,w⟩
    obtain ⟨g,v,_,e⟩ := angle_iff.mp w
    exact ⟨g,v,e⟩
  rintro ⟨g,v,e⟩
  exact ⟨g.turn,angle_iff.mpr ⟨g,v,rfl,e⟩⟩

theorem orientation_unique (l : 0<A.card) (e : A=A.image g.map) (u : A=A.image h.map)
    (m : g.mirror=h.mirror) (t : g.turn=h.turn) : g=h := by
  have q (x) : g.linearPart x=h.linearPart x := by
    change g.map x-g.map 0=h.map x-h.map 0
    simp only [Pose.map,m,t,add_sub_add_left_eq_sub]
  have a := g.bary A 0
  have c := h.bary A 0
  rw [← e,q] at a
  rw [← u] at c
  have d := bary_injective l (a.trans c.symm)
  rw [← g.action,← h.action,g.home_point,h.home_point] at d
  cases g
  cases h
  simp only [Pose.mk.injEq]
  exact ⟨d,t,m⟩

def timesReversing (g h : Pose) : Pose :=
  ⟨g.map h.center,g.turn-h.turn,!h.mirror⟩

theorem times_map (w : g.mirror=true) (h : Pose) :
    (timesReversing g h).map=g.map ∘ h.map := by
  let u := timesReversing g h
  have d (x) : u.chart.d x=(g.chart.comp h.chart).d x := by
    change u.chart.d x=g.chart.d (h.chart.d x)
    rw [Pose.direction,Pose.direction,Pose.direction,w]
    exact (by decide +kernel : ∀ (b : Bool) (i j x : I),
      Pose.bearing (!b) (i-j) x=Pose.bearing true i (Pose.bearing b j x))
        h.mirror g.turn h.turn x
  have z : u.chart.f 0=(g.chart.comp h.chart).f 0 := by
    change u.chart.f 0=g.chart.f (h.chart.f 0)
    rw [Pose.home_point,Pose.home_point,Pose.action]
    rfl
  change u.map=_
  ext p : 1
  rw [← Pose.action,u.chart.same_map _ z (d 0) (d 1)]
  change g.chart.f (h.chart.f p)=g.map (h.map p)
  rw [Pose.action,Pose.action]

theorem mate_card (p : ParityMotion true A A) : (angles A true).card=(angles A false).card := by
  obtain ⟨g,w,r⟩ := p
  have m (b : Bool) : (angles A b).card≤(angles A (!b)).card := by
    apply card_le_card_of_injOn (fun i => g.turn-i)
    · intro i e
      obtain ⟨h,y,t,v⟩ := angle_iff.mp e
      apply angle_iff.mpr
      refine ⟨timesReversing g h,congrArg Bool.not y,congrArg (fun x => g.turn-x) t,?_⟩
      rw [times_map w,← image_image,← v,← r]
    intro i _ j _ h
    exact (by decide : ∀ x y z : I, x-y=x-z → y=z) g.turn i j h
  exact le_antisymm (m true) (m false)

end PointGroup

end Hex.Honey
