import RegionKey
import TrineSigns

/-! A global order encoding determines the physical strongly connected
components. A named extremal coordinate also determines a physical room. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {A : Finset Pt} {β : Type} {r : β → β → Prop} {u v : V}

namespace Coding

theorem exposes {γ : Type} {s : γ → γ → Prop} (C : Coding A β r)
    (E : Coding A γ s) (m : u ∈ verts A) (n : v ∈ verts A)
    (b : r (C.label u) (C.label v)) : s (E.label u) (E.label v) := by
  apply state_detect E.law
  intro f w
  obtain ⟨g,q,e⟩ := C.decode (E.max_of w)
  rw [← E.truth_send f m,← E.truth_send f n,← e,C.truth_send _ m,C.truth_send _ n]
  exact q _ _ b

end Coding

namespace World
variable (D : World) (C : Coding D.A β r)
variable {x y : β}

/-- The label in the intrinsic order corresponding to a certificate label. -/
noncomputable def decoded (x : β) : D.Block :=
  D.lab (C.both x true).choose

theorem decoded_order (x y : β) : D.le (D.decoded C x) (D.decoded C y) ↔ r x y := by
  obtain ⟨a,p,_⟩ := (C.both x true).choose_spec
  obtain ⟨b,q,_⟩ := (C.both y true).choose_spec
  constructor
  · intro h
    have e := D.coding.exposes C a b h
    rwa [p,q] at e
  intro h
  exact C.exposes D.coding a b (by rwa [p,q])

theorem decoded_injective : Function.Injective (D.decoded C) := by
  intro x y e
  apply C.law.anti
  · rw [← D.decoded_order C,e]
    exact D.law.refl _
  rw [← D.decoded_order C,e]
  exact D.law.refl _

theorem decoded_lab (m : u ∈ D.U) : D.decoded C (C.label u)=D.lab u := by
  obtain ⟨a,p,_⟩ := (C.both (C.label u) true).choose_spec
  apply D.law.anti
  · exact C.exposes D.coding a m (by rw [p];exact C.law.refl _)
  exact C.exposes D.coding m a (by rw [p];exact C.law.refl _)

theorem decoded_surjective : Function.Surjective (D.decoded C) := by
  intro b
  obtain ⟨v,a,e,_⟩ := D.mark b true
  exact ⟨_,(D.decoded_lab C a).trans e⟩

theorem decoded_end (x : β) :
    D.Ends (D.decoded C x) ↔ First r x ∨ First (Rev r) x := by
  constructor
  · intro v
    exact v.imp
      (fun h y e => D.decoded_injective C (h _ ((D.decoded_order C y x).mpr e)))
      (fun h y e => D.decoded_injective C (h _ ((D.decoded_order C x y).mpr e)))
  intro v
  rcases v with h|h
  · left
    intro b e
    obtain ⟨z,rfl⟩ := D.decoded_surjective C b
    exact congrArg _ (h _ ((D.decoded_order C z x).mp e))
  right
  intro b e
  obtain ⟨z,rfl⟩ := D.decoded_surjective C b
  exact congrArg _ (h _ ((D.decoded_order C x z).mp e))

theorem decoded_room {p : Pt} (m : p ∈ D.A) (x : β) :
    p ∈ D.room (D.decoded C x) ↔ ∀ j, C.label (Honey.corner p j)=x := by
  rw [D.inRoom,and_iff_right m]
  constructor
  · intro w j
    obtain ⟨a,b⟩ := D.labelled.mp (w (has_corner _ j))
    exact D.decoded_injective C ((D.decoded_lab C a).trans b)
  intro h v b
  obtain ⟨j,rfl⟩ := mem_corners.mp b
  have u : Honey.corner p j ∈ D.U := has_vertex m j
  exact D.labelled.mpr ⟨u,by rw [← D.decoded_lab C u,h]⟩

end World
end Hex.Honey
