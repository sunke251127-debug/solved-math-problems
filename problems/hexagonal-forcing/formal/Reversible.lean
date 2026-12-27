import LeafSum

/-! Pay once per bit which can be reversed while all others stay
fixed. The formulation also makes sense on a subtree of regions. -/
namespace Hex
open Finset
open scoped Classical
variable {β : Type} [DecidableEq β] {r : β → β → Prop} {f : β → Bool}

def reverseAt (x : β) (f : β → Bool) := fun y => if y=x then !f x else f y

theorem reverse_other {x y : β} (n : y ≠ x) (f : β → Bool) : reverseAt x f y=f y :=
  if_neg n

theorem reverse_eq (x : β) (f : β → Bool) : reverseAt x f x=(!f x) := if_pos rfl

theorem reverse_only {g : β → Bool} {x : β}
    (h : ∀ y, y ≠ x → f y=g y) (n : g ≠ f) : reverseAt x f=g := by
  have e : f x ≠ g x := fun a => n (funext fun y => by
    by_cases b : y=x
    · subst y;exact a.symm
    exact (h _ b).symm)
  funext y
  by_cases b : y=x
  · subst y
    rw [reverse_eq]
    exact (show ∀ a b : Bool, a ≠ b → (!a)=b by decide) _ _ e
  rw [reverse_other b,h _ b]

theorem reverse_pins [Fintype β] (a : OrderLaw r) (p : OrderStates r f) (x : β) :
    x ∈ pins r f ↔ OrderStates r (reverseAt x f) := by
  have h := a.pin_iff p (univ.erase x)
  constructor
  · intro m
    by_contra n
    apply (mem_erase.mp ((h.mp ?_) m)).1 rfl
    intro g q e
    by_contra d
    have t := reverse_only (x:=x) (f:=f) (fun y l => e y (mem_erase.mpr ⟨l,mem_univ _⟩)) d
    exact n (t.symm ▸ q)
  intro z
  by_contra m
  have l : pins r f ⊆ univ.erase x := fun y g =>
    mem_erase.mpr ⟨fun e => m (e ▸ g),mem_univ _⟩
  have t := congrFun (h.mpr l _ z (fun _ e => (reverse_other (mem_erase.mp e).1 f).symm)) x
  rw [reverse_eq] at t
  simp at t

end Hex

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

noncomputable def movable (S : Finset D.Area) (s : D.Block → Bool) :=
  (D.scope S).filter fun b => reverseAt b s ∈ D.forms S

theorem can_move : b ∈ D.movable S s ↔ b ∈ D.scope S ∧ reverseAt b s ∈ D.forms S :=
  mem_filter

theorem movable_global [Nonempty D.Area] (g : s ∈ D.forms univ) :
    D.movable univ s=pins D.le s := by
  ext b
  have m : b ∈ D.scope univ := by
    obtain ⟨i,y⟩ := D.inside_some b
    exact D.in_scope.mpr ⟨i,mem_univ _,y⟩
  rw [D.can_move,and_iff_right m,D.global_form,reverse_pins D.law (D.global_form.mp g)]

theorem exact_frequency [Nonempty D.Area] (k : ℕ) :
    frequency D.A k=∑ s ∈ D.forms univ, if (D.movable univ s).card=k then 1 else 0 := by
  let F := (D.forms univ).filter fun s => (D.movable univ s).card=k
  have e : bin D.A k=F.image D.coding.send := by
    ext X
    rw [in_bin,mem_image]
    constructor
    · rintro ⟨m,g⟩
      obtain ⟨s,h,rfl⟩ := D.coding.decode m
      have p := D.global_form.mpr h
      refine ⟨s,mem_filter.mpr ⟨p,?_⟩,rfl⟩
      rw [D.movable_global p]
      exact (D.coding.price_iff h k).mp g
    rintro ⟨s,m,rfl⟩
    obtain ⟨p,h⟩ := mem_filter.mp m
    rw [D.movable_global p] at h
    have u := D.global_form.mp p
    exact ⟨D.coding.max_of u,(D.coding.price_iff u k).mpr h⟩
  rw [frequency,e,card_image_of_injective _ D.coding.inject,← count_sum]

end Hex.Honey.World
