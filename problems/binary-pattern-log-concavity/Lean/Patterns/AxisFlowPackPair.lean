import Patterns.AxisFlowPackProof

/-!
# Signed arithmetic without signed digits

A value stores the two natural evaluations of a
difference. Their polynomial interpretation is a
proposition and is erased from the numeric check.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

structure Pair where
  pos : ℕ → ℕ
  neg : ℕ → ℕ

instance : Add Pair := ⟨fun a b =>
  ⟨fun t => a.pos t+b.pos t,fun t => a.neg t+b.neg t⟩⟩

instance : Sub Pair := ⟨fun a b =>
  ⟨fun t => a.pos t+b.neg t,fun t => a.neg t+b.pos t⟩⟩

instance : Mul Pair := ⟨fun a b =>
  ⟨fun t => a.pos t*b.pos t+a.neg t*b.neg t,
   fun t => a.pos t*b.neg t+a.neg t*b.pos t⟩⟩

def num (n : ℕ) : Pair := ⟨fun _ => n,fun _ => 0⟩

def affine (a b j : ℕ) : Pair := ⟨fun t => (a+b*t)^j,fun _ => 0⟩

def Models (x : ℝ) (a : Pair) (u : ℝ) : Prop :=
  ∃ p q : Polynomial ℕ, (∀ t, p.eval t = a.pos t) ∧ (∀ t, q.eval t = a.neg t) ∧
    u = p.eval₂ (Nat.castRingHom ℝ) x - q.eval₂ (Nat.castRingHom ℝ) x

theorem models_num (x : ℝ) (n : ℕ) : Models x (num n) n := by
  refine ⟨C n,0,?_,?_,?_⟩ <;> simp [num]

theorem models_affine (x : ℝ) (a b j : ℕ) :
    Models x (affine a b j) (((a:ℝ)+b*x)^j) := by
  refine ⟨(C a+C b*X)^j,0,?_,?_,?_⟩ <;>
    simp [affine,eval₂_pow,eval₂_mul]

end Packed
end Patterns.Weighted.AxisFlow
