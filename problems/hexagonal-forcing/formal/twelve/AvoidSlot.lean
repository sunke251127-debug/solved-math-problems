import SmallResult
import WindowRoot

/-! A translation is determined as soon as a single cell of the putative 22-cell subconfiguration is placed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


namespace Grow
variable {D E : List Pt} {i : I} {b : Bool} {g : Pose}

def relocate (p q : Pt) (i : I) (b : Bool) : Pose :=
  ⟨q-(Pose.mk 0 i b).map p,i,b⟩

theorem relocate_actual (p : Pt) (g : Pose) : relocate p (g.map p) g.turn g.mirror=g := by
  cases g
  simp [relocate,Pose.map]

def NoSlot (D E : List Pt) := (D.headD 0 ∈ D) ∧
  ∀ i : I, ∀ b : Bool, ∀ q ∈ E, ¬∀ p ∈ D, (relocate (D.headD 0) q i b).map p ∈ E

theorem NoSlot.reject (a : NoSlot D E) (g : Pose) : ¬ D.toFinset.image g.map ⊆ E.toFinset := by
  intro h
  have t (p : Pt) (i : p ∈ D) : g.map p ∈ E :=
    List.mem_toFinset.mp (h (mem_image_of_mem _ (List.mem_toFinset.mpr i)))
  have u := a.2 g.turn g.mirror _ (t _ a.1)
  rw [relocate_actual] at u
  exact u t

theorem NoSlot.outside (a : NoSlot D E) (p : Congruent D.toFinset A)
    (q : Congruent E.toFinset B) : ¬ A ⊆ B := by
  rintro h
  obtain ⟨_,F,rfl⟩ := q
  have e : Congruent A (A.image F.inverse.f) := ⟨_,F.inverse,rfl⟩
  obtain ⟨g,u⟩ := Congruent.pose_iff.mp (p.trans e)
  have t := image_mono F.inverse.f h
  rw [F.unimage,u] at t
  exact a.reject g t

end Grow

end Hex.Honey
