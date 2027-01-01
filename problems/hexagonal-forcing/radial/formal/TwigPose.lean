import TwigStep
import DirectMotion

/-! Compose socket frames explicitly, including the parity of the legal independent-set change. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

def rotateTurn (b : Bool) (i j : I) : I := if b then i-j else i+j

def attach (g r : Pose) : Pose :=
  ⟨g.map r.center,rotateTurn g.mirror g.turn r.turn,xor g.mirror r.mirror⟩

theorem attach_map (g h : Pose) : (attach g h).map=g.map ∘ h.map := by
  have q : ∀ a b : Bool, ∀ i j x : I,
      Pose.bearing (xor a b) (rotateTurn a i j) x=
        Pose.bearing a i (Pose.bearing b j x) := by decide +kernel
  have d (x) : (attach g h).chart.d x=(g.chart.comp h.chart).d x := by
    change (attach g h).chart.d x=g.chart.d (h.chart.d x)
    rw [Pose.direction,Pose.direction,Pose.direction]
    exact q _ _ _ _ _
  have z : (attach g h).chart.f 0=(g.chart.comp h.chart).f 0 := by
    change (attach g h).chart.f 0=g.chart.f (h.chart.f 0)
    rw [Pose.home_point,Pose.home_point,Pose.action]
    rfl
  ext p : 1
  rw [← Pose.action,(attach g h).chart.same_map _ z (d 0) (d 1)]
  change g.chart.f (h.chart.f p)=g.map (h.map p)
  rw [Pose.action,Pose.action]

theorem attach_area (g h : Pose) :
    (outlet (attach g h)).area=(outlet h).area.image g.map := by
  change socket.image _=(socket.image h.map).image g.map
  rw [image_image,attach_map]

theorem attach_tip (g h : Pose) : tip (attach g h)=g.map (tip h) := by
  rw [tip,attach_map]
  rfl

theorem attach_rear (g h : Pose) : rear (attach g h)=g.map (rear h) := by
  rw [rear,attach_map]
  rfl

theorem attach_bit (g h : Pose) :
    (outlet (attach g h)).bit=recolour (!tint g.turn) (outlet h).bit := by
  have q : ∀ b : Bool, ∀ i j : I, tint (rotateTurn b i j)=recolour (!tint i) (tint j) :=
    by decide +kernel
  exact q _ _ _

end Radial
end Hex.Honey
