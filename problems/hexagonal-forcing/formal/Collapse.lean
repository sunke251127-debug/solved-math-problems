import Basics
/-! Passing to the quotient of mutual reachability preserves the minimum
number of pinned coordinates. No assumption about the size of a fibre. -/
namespace Hex

variable {V W : Type}
open Finset

theorem compress {P : Family V} {Q : Family W} (π : V → W)
    (surj : Function.Surjective π)
    (sound : ∀ g, Q g → P (g ∘ π))
    (complete : ∀ f, P f → ∃ g, Q g ∧ f = g ∘ π) (n : ℕ) :
    Upper P n ↔ Upper Q n := by
  classical
  constructor
  · rintro ⟨f,hf,S,hi,hn⟩
    obtain ⟨g,hg,rfl⟩ := complete f hf
    refine ⟨g,hg,S.image π,?_,card_image_le.trans hn⟩
    intro h hh a
    have eq := hi (h ∘ π) (sound _ hh) (fun v hv => a (π v) (mem_image_of_mem _ hv))
    funext w
    obtain ⟨v,rfl⟩ := surj w
    exact congrFun eq v
  · rintro ⟨g,hg,S,hi,hn⟩
    choose τ ht using surj
    refine ⟨g ∘ π,sound _ hg,S.image τ,?_,card_image_le.trans hn⟩
    intro f hf a
    obtain ⟨h,hh,rfl⟩ := complete f hf
    have eq : h = g := by
      apply hi _ hh
      intro w hw
      simpa only [Function.comp_apply,ht] using a (τ w) (mem_image_of_mem _ hw)
    rw [eq]

open Relation

theorem monotone_path {E : V → V → Prop} {f : V → Bool} (hf : OrderStates E f)
    {x y : V} (p : ReflTransGen E x y) (hx : f x = true) : f y = true := by
  induction p with
  | refl => exact hx
  | tail _ h ih => exact hf _ _ h ih

/-- The fibres are precisely the strong components.
The quotient relation is reachability on those fibres. -/
theorem scc_forcing (E : V → V → Prop) (r : W → W → Prop) (π : V → W)
    (surj : Function.Surjective π)
    (path : ∀ x y, r (π x) (π y) ↔ ReflTransGen E x y) (n : ℕ) :
    Upper (OrderStates E) n ↔ Upper (OrderStates r) n := by
  apply compress π surj
  · intro g hg a b h
    exact hg _ _ ((path a b).mpr (.single h))
  · intro f hf
    choose τ ht using surj
    have geq (x : V) : f (τ (π x)) = f x := by
      have hx : r (π x) (π x) := (path x x).mpr .refl
      have hxy : ReflTransGen E x (τ (π x)) := (path _ _).mp (by rw [ht]; exact hx)
      have hyx : ReflTransGen E (τ (π x)) x := (path _ _).mp (by rw [ht]; exact hx)
      exact Bool.eq_iff_iff.mpr ⟨monotone_path hf hyx,monotone_path hf hxy⟩
    refine ⟨fun w => f (τ w),?_,funext fun x => (geq x).symm⟩
    intro x y h
    apply monotone_path hf
    exact (path _ _).mp (by rw [ht,ht];exact h)
end Hex
