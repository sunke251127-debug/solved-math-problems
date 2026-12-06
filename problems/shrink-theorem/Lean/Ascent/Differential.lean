import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Ascent.Differential

open Polynomial
open scoped Polynomial PowerSeries

noncomputable section

/-- Applying Q(θ), with θ = X d/dX. The monomials Xⁿ are eigenvectors
of θ with eigenvalue n. -/
def eulerPoly (Q : ℝ[X]) (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => Q.eval (n:ℝ) * PowerSeries.coeff n f

@[simp] theorem coeff_eulerPoly (Q : ℝ[X]) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (eulerPoly Q f) = Q.eval (n:ℝ) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk ..

@[simp] theorem eulerPoly_zero (f : PowerSeries ℝ) : eulerPoly 0 f = 0 := by
  ext n; simp

theorem eulerPoly_X (f : PowerSeries ℝ) :
    eulerPoly X f = PowerSeries.X * PowerSeries.derivative ℝ f := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    simp only [coeff_eulerPoly, eval_X, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, Nat.cast_succ]
    ring

theorem eulerPoly_C (c : ℝ) (f : PowerSeries ℝ) :
    eulerPoly (C c) f = PowerSeries.C c * f := by
  ext n
  simp [PowerSeries.coeff_C_mul]

theorem eulerPoly_add (p q : ℝ[X]) (f : PowerSeries ℝ) :
    eulerPoly (p+q) f = eulerPoly p f + eulerPoly q f := by
  ext n
  simp [add_mul]

theorem eulerPoly_mul (p q : ℝ[X]) (f : PowerSeries ℝ) :
    eulerPoly (p*q) f = eulerPoly p (eulerPoly q f) := by
  ext n
  simp [mul_assoc]

/-- The order of the X powers has been reversed so that coefficient extraction
yields forward shifts 0,…,d−1 without reversing a finite sum. -/
def eulerOperator {d : ℕ} (Q : Fin d → ℝ[X]) (f : PowerSeries ℝ) : PowerSeries ℝ :=
  ∑ i, PowerSeries.X^(d-1-i.val) * eulerPoly (Q i) f

theorem euler_equation_gives_recurrence (a : ℕ → ℝ) {d : ℕ} (Q : Fin d → ℝ[X])
    (hnz : ∃ i, Q i ≠ 0) (h : eulerOperator Q (PowerSeries.mk a) = 0) :
    ∃ P : Fin d → ℝ[X], (∃ i, P i ≠ 0) ∧
      ∀ n : ℕ, ∑ i, (P i).eval (n:ℝ) * a (n+i) = 0 := by
  let P (i : Fin d) := (Q i).comp (X+C (i:ℝ))
  refine ⟨P,?_,?_⟩
  · obtain ⟨i,hi⟩ := hnz
    exact ⟨i,fun he => hi (Polynomial.comp_X_add_C_eq_zero_iff.mp he)⟩
  · intro n
    have he := congrArg (fun f : PowerSeries ℝ => PowerSeries.coeff (n+(d-1)) f) h
    dsimp only at he
    rw [eulerOperator, map_sum, map_zero] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have hidx : n+(d-1) = n+i.val+(d-1-i.val) := by omega
    rw [hidx, PowerSeries.coeff_X_pow_mul, coeff_eulerPoly, PowerSeries.coeff_mk]
    simp [P, Polynomial.eval_comp]

/-- A sequence with no polynomial-coefficient recurrence has no nontrivial
homogeneous linear formal differential equation written in Euler normal form. -/
theorem no_euler_equation (a : ℕ → ℝ)
    (hnon : ∀ {d : ℕ} (P : Fin d → ℝ[X]), (∃ i, P i ≠ 0) → ∀ start : ℕ,
      ¬ ∀ n ≥ start, ∑ i, (P i).eval (n:ℝ)*a (n+i) = 0)
    {d : ℕ} (Q : Fin d → ℝ[X]) (hnz : ∃ i, Q i ≠ 0) :
    eulerOperator Q (PowerSeries.mk a) ≠ 0 := by
  intro h
  obtain ⟨P,hP,recurrence⟩ := euler_equation_gives_recurrence a Q hnz h
  exact hnon P hP 0 (fun n _ => recurrence n)

/-- A falling-factorial polynomial indexed by the derivative order. -/
def falling : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => X * (falling i).comp (X-1)

private theorem X_eulerPoly_derivative (q : ℝ[X]) (f : PowerSeries ℝ) :
    PowerSeries.X * eulerPoly q (PowerSeries.derivative ℝ f) =
      eulerPoly (X*q.comp (X-1)) f := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Polynomial.eval_comp, mul_comm, mul_assoc, mul_left_comm]

theorem pow_derivative_eq_falling (i : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.X^i * (PowerSeries.derivative ℝ)^[i] f = eulerPoly (falling i) f := by
  induction i generalizing f with
  | zero =>
    ext n
    simp [falling]
  | succ i ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih, falling, X_eulerPoly_derivative]

private theorem eulerPoly_sum {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) (f : PowerSeries ℝ) :
    eulerPoly (∑ i, p i) f = ∑ i, eulerPoly (p i) f := by
  ext n
  simp [Polynomial.eval_finset_sum, Finset.sum_mul]

private theorem eulerPoly_ite (c : Prop) [Decidable c] (q : ℝ[X]) (f : PowerSeries ℝ) :
    eulerPoly (if c then q else 0) f = if c then eulerPoly q f else 0 := by
  split_ifs
  · rfl
  · ext n; simp

/-- Group any finite family of terms by its power of X. The resulting
polynomials do not depend on the argument formal series. -/
private theorem group_euler_terms {ι : Type*} [Fintype ι] (r : ι → ℕ) (q : ι → ℝ[X]) :
    ∃ d, ∃ Q : Fin d → ℝ[X], ∀ f : PowerSeries ℝ,
      (∑ t, PowerSeries.X^(r t)*eulerPoly (q t) f) = eulerOperator Q f := by
  classical
  let B := ∑ t, r t
  let Q (i : Fin (B+1)) := ∑ t, if i.val = B-r t then q t else 0
  refine ⟨B+1,Q,?_⟩
  intro f
  unfold eulerOperator
  simp only [Q, Nat.add_sub_cancel, eulerPoly_sum, eulerPoly_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hr : r t ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) (Finset.mem_univ t)
  let i : Fin (B+1) := ⟨B-r t, by omega⟩
  rw [Finset.sum_eq_single i]
  · simp [i, Nat.sub_sub_self hr]
  · intro b _ hb
    have hne : b.val ≠ B-r t := fun e => hb (Fin.ext e)
    simp [hne]
  · simp

def ordinaryOperator {d : ℕ} (p : Fin d → ℝ[X]) (f : PowerSeries ℝ) : PowerSeries ℝ :=
  ∑ i, (p i : PowerSeries ℝ) * (PowerSeries.derivative ℝ)^[i.val] f

private theorem polynomialExpansion (p : ℝ[X]) :
    (p : PowerSeries ℝ) = ∑ j : Fin (p.natDegree+1),
      PowerSeries.C (p.coeff j)*PowerSeries.X^j.val := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) p.as_sum_range_C_mul_X_pow
  rw [map_sum, ← Fin.sum_univ_eq_sum_range] at h
  simpa using h

/-- Clear the finitely many negative X powers when replacing D^i with
X^(-i) times the falling-factorial polynomial in θ. -/
theorem normalize_ordinary {d : ℕ} (p : Fin d → ℝ[X]) :
    ∃ D, ∃ Q : Fin D → ℝ[X], ∀ f : PowerSeries ℝ,
      PowerSeries.X^d * ordinaryOperator p f = eulerOperator Q f := by
  classical
  let I := (i : Fin d) × Fin ((p i).natDegree+1)
  let r (t : I) := d + t.2.val - t.1.val
  let q (t : I) := C ((p t.1).coeff t.2.val) * falling t.1.val
  obtain ⟨D,Q,hQ⟩ := group_euler_terms r q
  refine ⟨D,Q,?_⟩
  intro f
  rw [← hQ f, Fintype.sum_sigma]
  unfold ordinaryOperator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [polynomialExpansion (p i),Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hi := i.isLt
  have hidx : d+j.val-i.val+i.val = d+j.val := by omega
  dsimp only [r,q]
  rw [eulerPoly_mul, eulerPoly_C, ← pow_derivative_eq_falling]
  have hex : (PowerSeries.X:PowerSeries ℝ)^d * PowerSeries.X^j.val =
      PowerSeries.X^(d+j.val-i.val)*PowerSeries.X^i.val := by
    rw [← pow_add, ← pow_add, hidx]
  calc
    _ = (PowerSeries.X^d * PowerSeries.X^j.val) *
        (PowerSeries.C ((p i).coeff j.val) * (PowerSeries.derivative ℝ)^[i.val] f) := by ring
    _ = _ := by rw [hex]; ring

private theorem iter_derivative_coe (i : ℕ) (q : ℝ[X]) :
    (PowerSeries.derivative ℝ)^[i] (q : PowerSeries ℝ) =
      ((Polynomial.derivative^[i] q : ℝ[X]) : PowerSeries ℝ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, PowerSeries.derivative_coe]

/-- The least nonzero derivative coefficient can be isolated by testing
the operator on a single monomial. -/
private theorem ordinary_faithful {d : ℕ} (p : Fin d → ℝ[X]) (hp : ∃ i, p i ≠ 0) :
    ∃ f, ordinaryOperator p f ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i : Fin d => p i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,by simpa [S] using hi⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S (fun i : Fin d => i.val) hS
  have hpk : p k ≠ 0 := by simpa [S] using hk
  let g : ℝ[X] := X^k.val
  refine ⟨(g : PowerSeries ℝ),?_⟩
  unfold ordinaryOperator
  rw [Finset.sum_eq_single k]
  · rw [iter_derivative_coe, ← Polynomial.coe_mul]
    intro he
    apply (mul_ne_zero hpk ?_) (Polynomial.coe_eq_zero_iff.mp he)
    dsimp [g]
    rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one]
    exact Polynomial.C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero k.val)
  · intro i _ hik
    by_cases hpi : p i = 0
    · simp [hpi]
    have hki := hmin i (by simpa [S] using hpi)
    have hne : i.val ≠ k.val := fun e => hik (Fin.ext e)
    have hgt : k.val < i.val := by omega
    rw [iter_derivative_coe]
    have hz : Polynomial.derivative^[i.val] g = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      simpa [g] using hgt
    simp [hz]
  · simp

/-- Ordinary homogeneous polynomial-coefficient formal differential equations,
with arbitrary coefficient polynomials and derivative orders. -/
theorem no_ordinary_equation (a : ℕ → ℝ)
    (hnon : ∀ {d : ℕ} (P : Fin d → ℝ[X]), (∃ i, P i ≠ 0) → ∀ start : ℕ,
      ¬ ∀ n ≥ start, ∑ i, (P i).eval (n:ℝ)*a (n+i) = 0)
    {d : ℕ} (p : Fin d → ℝ[X]) (hp : ∃ i, p i ≠ 0) :
    ordinaryOperator p (PowerSeries.mk a) ≠ 0 := by
  classical
  obtain ⟨D,Q,hQ⟩ := normalize_ordinary p
  have hnz : ∃ i, Q i ≠ 0 := by
    by_contra! hzero
    obtain ⟨g,hg⟩ := ordinary_faithful p hp
    apply hg
    ext n
    have hcoeff := congrArg (fun f : PowerSeries ℝ => PowerSeries.coeff (n+d) f) (hQ g)
    simp [eulerOperator,hzero] at hcoeff
    simpa using hcoeff
  intro h
  apply no_euler_equation a hnon Q hnz
  rw [← hQ, h, mul_zero]


end
end Ascent.Differential
