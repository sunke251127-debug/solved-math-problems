import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Agreement on coordinates and extremal size of an identifying set.
A coordinate can be fixed either to false (choose the white endpoint)
or to true (choose the black endpoint).
-/
namespace Hex
open Finset

abbrev Family (V : Type) := (V → Bool) → Prop

variable {V : Type} {f g : V → Bool} {S : Finset V} {P : Family V} {k : ℕ}

def Agrees (S : Finset V) (f g : V → Bool) : Prop := ∀ v ∈ S, f v = g v

def Identifies (P : Family V) (f : V → Bool) (S : Finset V) : Prop :=
  ∀ g, P g → Agrees S f g → g = f

def Lower (P : Family V) (k : ℕ) : Prop :=
  ∀ (f : V → Bool), P f → ∀ S : Finset V, Identifies P f S → k ≤ S.card

def Upper (P : Family V) (k : ℕ) : Prop :=
  ∃ (f : V → Bool), P f ∧ ∃ S : Finset V, Identifies P f S ∧ S.card ≤ k

theorem Lower.le (h : Lower P k) {a : ℕ} (hu : Upper P a) : k ≤ a := by
  obtain ⟨f,hf,S,hs,ha⟩ := hu
  exact (h f hf S hs).trans ha

theorem must_hit (hf : Identifies P f S) (hg : P g) (hgf : g ≠ f) :
    ∃ v ∈ S, f v ≠ g v := by
  by_contra! h
  exact hgf (hf g hg h)

def OrderStates (r : V → V → Prop) : Family V :=
  fun f => ∀ x y, r x y → f x = true → f y = true

theorem order_dual {r : V → V → Prop} (h : OrderStates r f) :
    OrderStates (fun x y => r y x) (fun v => ! f v) := by
  intro x y hy hx
  cases he : f y with
  | false => simp [he]
  | true =>
    have e := h _ _ hy he
    simp [e] at hx

theorem lower_dual {r : V → V → Prop} (h : Lower (OrderStates r) k) :
    Lower (OrderStates (fun x y => r y x)) k := by
  intro f hf S hs
  apply h (fun v => ! f v) (order_dual hf) S
  intro g hg hagr
  have hgf := hs (fun v => ! g v) (order_dual hg) (by
    intro v hv
    simp [← hagr v hv])
  funext v
  have := congrFun hgf v
  simp only at this
  rw [← this]
  simp

/-- Mark states 1 in A and 0 in B. If each coordinate is covered in
one of the two directions and the pins are consistent, propagation suffices. -/
theorem order_cover [DecidableEq V] {r : V → V → Prop}
    (refl : ∀ x, r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (A B : Finset V)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ r a b)
    (cover : ∀ v, (∃ a ∈ A, r a v) ∨ (∃ b ∈ B, r v b)) :
    Upper (OrderStates r) (A.card + B.card) := by
  classical
  let f : V → Bool := fun v => decide (∃ a ∈ A, r a v)
  have vf : OrderStates r f := by
    intro x y hxy hx
    obtain ⟨a,ha,hax⟩ := of_decide_eq_true hx
    exact decide_eq_true ⟨a,ha,trans _ _ _ hax hxy⟩
  have left : ∀ a ∈ A, f a = true :=
    fun a ha => decide_eq_true ⟨a,ha,refl a⟩
  have right : ∀ b ∈ B, f b ≠ true := by
    intro b hb h
    obtain ⟨a,ha,hab⟩ := of_decide_eq_true h
    exact sep a ha b hb hab
  refine ⟨f,vf,A ∪ B,?_,card_union_le _ _⟩
  intro g hg heq
  funext v
  rcases cover v with ⟨a,ha,hav⟩|⟨b,hb,hvb⟩
  · have ea := heq a (mem_union_left B ha)
    exact (hg a v hav (ea.symm.trans (left a ha))).trans (vf a v hav (left a ha)).symm
  · have eb := heq b (mem_union_right A hb)
    have ng : g v ≠ true := fun ht => right b hb (eb.trans (hg v b hvb ht))
    have nf : f v ≠ true := fun ht => right b hb (vf v b hvb ht)
    exact (Bool.eq_false_iff.mpr ng).trans (Bool.eq_false_iff.mpr nf).symm

end Hex
