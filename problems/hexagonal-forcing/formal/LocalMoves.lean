import Reversible

/-! Moving in a single region is equivalent to changing one of
the certified local coordinates. This equivalence respects gates and
the number of remaining moves. -/
namespace Hex.Honey.World.Key
open Finset
open scoped Classical
variable {β : Type} [DecidableEq β] [Fintype β] {r : β → β → Prop} {c : Bool}
variable {D : World} {i : D.Area} {t u : D.Gate} (K : D.Key i r c)
variable {b : D.Block} {f : β → Bool}

omit [Fintype β] in
theorem reverse_row (m : b ∈ D.sites i) (f : β → Bool) :
    reverseAt b (K.row f)=K.row (reverseAt (K.slot b) f) := by
  funext x
  by_cases n : x=b
  · subst x
    rw [reverse_eq,K.here m,K.here m,reverse_eq]
    cases c <;> cases f (K.slot b) <;> rfl
  rw [reverse_other n]
  by_cases g : x ∈ D.sites i
  · rw [K.here g,K.here g,reverse_other (fun w => n (K.inj _ g _ m w))]
  simp [row,g]

theorem move_pins (l : OrderStates r f) (m : b ∈ D.sites i) :
    b ∈ D.movable {i} (K.row f) ↔ K.slot b ∈ pins r f := by
  have h : b ∈ D.scope {i} := D.in_scope.mpr ⟨i,mem_singleton_self _,m⟩
  rw [D.can_move,and_iff_right h,reverse_pins K.law l,K.reverse_row m]
  refine ⟨fun g => ?_,fun a => K.row_ok a⟩
  obtain ⟨x,z,u⟩ := K.row_full g
  exact K.row_inj u ▸ z

theorem move_map (l : OrderStates r f) :
    (D.movable {i} (K.row f)).image K.slot=pins r f ∧
    Set.InjOn K.slot ↑(D.movable {i} (K.row f)) := by
  have h : D.movable {i} (K.row f) ⊆ D.sites i := by
    intro b v
    have a := (D.can_move.mp v).1
    simpa [scope] using a
  refine ⟨?_,fun b z x y => K.inj _ (h z) _ (h y)⟩
  ext t
  constructor
  · rintro g
    obtain ⟨b,z,rfl⟩ := mem_image.mp g
    exact (K.move_pins l (h z)).mp z
  intro g
  obtain ⟨b,m,rfl⟩ := K.onto t
  exact mem_image.mpr ⟨_,(K.move_pins l m).mpr g,rfl⟩

theorem move_size (l : OrderStates r f) :
    (D.movable {i} (K.row f)).card=(pins r f).card := by
  rw [← (K.move_map l).1,card_image_iff.mpr (K.move_map l).2]

end Hex.Honey.World.Key
