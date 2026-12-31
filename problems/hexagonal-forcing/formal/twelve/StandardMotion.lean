import AngleForm

/-! The model of a stabilizer has a specified base point and reference mirror. Both its angles and its translation parts are prescribed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def baseTurn (r : ℕ) (s e : Bool) : I :=
  if e then 5 else if r=1 ∧ s=true then 0 else 1

def Anchored (e : Bool) (g : Pose) : Prop :=
  if e then g.map 0+g.map (1,0)=(1,0) else g.map 0=0

def Model (r : ℕ) (b s e : Bool) (g : Pose) : Prop :=
  Anchored e g ∧
  (if g.mirror then b=true ∧ g.turn ∈ reverseSet r (baseTurn r s e)
   else g.turn ∈ directSet r)

theorem anchored_unique (t : g.turn=h.turn) (d : g.mirror=h.mirror)
    (x : Anchored e g) (y : Anchored e h) : g=h := by
  have a : g.center=h.center := by
    cases e <;> simp [Anchored,Pose.map,d,t,Prod.ext_iff] at x y ⊢ <;> omega
  cases g
  cases h
  simp only [Pose.mk.injEq]
  exact ⟨a,t,d⟩

theorem matches_model (u : Has A r b)
    (p : ∀ h : Pose, A=A.image h.map → Anchored e h)
    (q : b=true → baseTurn r s e ∈ angles A true) (g : Pose) :
    A=A.image g.map ↔ Model r b s e g := by
  have z : (if g.mirror then b=true ∧ g.turn ∈ reverseSet r (baseTurn r s e)
      else g.turn ∈ directSet r) ↔ g.turn ∈ angles A g.mirror := by
    cases g.mirror
    · rw [direct_angles u.1]
      rfl
    cases b
    · simp [no_reversing u]
    simp [reverse_angles u.1 (q rfl)]
  rw [Model,z]
  constructor
  · intro v
    exact ⟨p g v,angle_iff.mpr ⟨g,rfl,rfl,v⟩⟩
  rintro ⟨m,n⟩
  obtain ⟨h,y,t,v⟩ := angle_iff.mp n
  rw [← anchored_unique t y (p h v) m]
  exact v

end PointGroup

end Hex.Honey
