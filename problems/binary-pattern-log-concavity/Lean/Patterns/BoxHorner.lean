import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Iterated integer polynomial arithmetic for coefficient certificates

An operation table supplies exact arithmetic, a constant coefficient
and an all-coefficients-nonnegative test. A list adds one variable,
constant coefficient first. The same proof therefore covers any
number of variables. No external polynomial expansion is trusted.
-/

noncomputable section
namespace Patterns.Weighted.CoefficientBox

structure Ops (A : Type) where
  zero : A
  sum : A → A → A
  mul : A → A → A
  int : ℤ → A
  nn : A → Bool
  const : A → ℤ

def base : Ops ℤ := ⟨0,(·+·),(·*·),id,fun a => decide (0 ≤ a),id⟩

variable {A : Type} (o : Ops A)

def plus : List A → List A → List A
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l,b :: r => o.sum a b :: plus l r

def times (a : A) : List A → List A
  | [] => []
  | b :: r => o.mul a b :: times a r

def product : List A → List A → List A
  | [], _ => []
  | _ :: _, [] => []
  | a :: l, b :: r =>
    plus o (times o a (b :: r)) (o.zero :: product l (b :: r))

def up : Ops (List A) :=
  ⟨[],plus o,product o,fun a => [o.int a],fun f => f.all o.nn,fun f => o.const (f.headD o.zero)⟩

def horner (t : ℝ) (v : A → ℝ) : List A → ℝ
  | [] => 0
  | a :: f => v a + t * horner t v f

structure Evaluates (v : A → ℝ) : Prop where
  zero : v o.zero = 0
  sum : ∀ a b, v (o.sum a b) = v a + v b
  mul : ∀ a b, v (o.mul a b) = v a * v b
  int : ∀ a, v (o.int a) = (a:ℝ)

structure Positive (v : A → ℝ) : Prop where
  zero : o.const o.zero = 0
  bounds : ∀ a, o.nn a = true → 0 ≤ o.const a ∧ (o.const a:ℝ) ≤ v a

theorem base_eval : Evaluates base (fun a => (a:ℝ)) :=
  ⟨Int.cast_zero,Int.cast_add,Int.cast_mul,fun _ => rfl⟩

theorem base_pos : Positive base (fun a => (a:ℝ)) := by
  refine ⟨rfl,fun a ha => ⟨?_,le_rfl⟩⟩
  exact of_decide_eq_true ha

variable {o} {v : A → ℝ} (h : Evaluates o v) (t : ℝ)

namespace Evaluates
include h

theorem add_list (f g : List A) :
    horner t v (plus o f g) = horner t v f + horner t v g := by
  induction f generalizing g with
  | nil => simp [plus,horner]
  | cons a l ih =>
    cases g with
    | nil => simp [plus,horner]
    | cons b r =>
      rw [plus,horner,h.sum,ih,horner,horner]
      ring

theorem scale_list (a : A) (f : List A) :
    horner t v (times o a f) = v a * horner t v f := by
  induction f with
  | nil => simp [times,horner]
  | cons b r ih =>
    rw [times,horner,h.mul,ih,horner]
    ring

theorem mul_list (f g : List A) :
    horner t v (product o f g) = horner t v f * horner t v g := by
  induction f with
  | nil => simp [product,horner]
  | cons a l ih =>
    cases g with
    | nil => simp [product,horner]
    | cons b r =>
      simp only [product,h.add_list,h.scale_list,horner,h.zero,ih]
      ring

theorem lift : Evaluates (up o) (horner t v) := by
  refine ⟨rfl,h.add_list t,h.mul_list t,?_⟩
  intro a
  simp [up,horner,h.int]

end Evaluates

theorem Positive.lift (h₀ : Positive o v) {u : ℝ} (hu : 0 ≤ u) :
    Positive (up o) (horner u v) := by
  refine ⟨h₀.zero,?_⟩
  intro f
  induction f with
  | nil =>
    intro _
    change 0 ≤ o.const o.zero ∧ (o.const o.zero:ℝ) ≤ 0
    simp [h₀.zero]
  | cons a l ih =>
    intro ha
    change (a :: l).all o.nn = true at ha
    rw [List.all_cons,Bool.and_eq_true] at ha
    obtain ⟨hl,hle⟩ := ih ha.2
    obtain ⟨h₁,h₂⟩ := h₀.bounds a ha.1
    have hn := (Int.cast_nonneg hl : (0:ℝ) ≤ _).trans hle
    exact ⟨h₁,h₂.trans (le_add_of_nonneg_right (mul_nonneg hu hn))⟩

end Patterns.Weighted.CoefficientBox
