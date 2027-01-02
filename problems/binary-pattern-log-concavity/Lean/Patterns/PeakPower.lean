import Patterns.BulkWitness

/-!
# Two estimates on the omitted power

The tangent inequality works on both sides of a proposed contact.
The extra factor y³ is controlled without estimating a derivative.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier Real

def edge (p : ℕ) := 1 - 12/(p:ℝ)

variable {p : ℕ} {x r y : ℝ}

theorem power_line (n : ℕ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    r^n + (n:ℝ)*r^(n-1)*(x-r) ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (n:ℝ)*r^(n-1)*r = n*r^n := by
      rcases n with _|n
      · simp
      simp [pow_succ,mul_assoc]
    have hi := mul_le_mul_of_nonneg_right ih hx
    have ht := mul_nonneg (show (0:ℝ) ≤ n*r^(n-1) by positivity) (sq_nonneg (x-r))
    rw [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,pow_succ]
    linarith only [hi,ht,congrArg (fun v => v*(x-r)) he]

theorem edge_mem (hp : 37 ≤ p) : 0 < edge p ∧ edge p < 1 := by
  have hi : (37:ℝ) ≤ p := by exact_mod_cast hp
  have hh : (0:ℝ) < p := by linarith
  unfold edge
  exact ⟨sub_pos.mpr ((div_lt_one hh).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

theorem le_edge (hp : 37 ≤ p) (hy : 12 ≤ radius p x) : x ≤ edge p := by
  have hh : 0 < p := by omega
  unfold radius at hy
  unfold edge
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hy]

theorem cube {d : ℝ} (hp : 37 ≤ p) (hx : 0 < x) (hd : 0 ≤ d)
    (hy : 12+8*d ≤ radius p x) :
    radius p x ^ 3 * x^(p-2) * exp (5.89*d) ≤ 12^3 * edge p^(p-2) := by
  have hi : (37:ℝ) ≤ p := by exact_mod_cast hp
  have hi' : (0:ℝ) < p := by linarith
  have ht : (0:ℝ) < p-12 := by linarith
  have hu := (edge_mem hp).1
  have hh : 0 < radius p x := by linarith
  let u := (radius p x-12)/12
  let v := -(radius p x-12)/((p:ℝ)-12)
  have h1 : radius p x ≤ 12*exp u := by
    have he := add_one_le_exp u
    unfold u at he ⊢
    linarith only [he]
  have h2 : x ≤ edge p*exp v := by
    have he : x = edge p*(v+1) := by
      unfold v radius edge
      field_simp
      ring
    exact he.trans_le (mul_le_mul_of_nonneg_left (add_one_le_exp v) hu.le)
  have hv : ↑(p-2)*v ≤ -(radius p x-12) := by
    rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat]
    unfold v
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith only [hy,hd]
  have he : 3*u + ↑(p-2)*v + 5.89*d ≤ 0 := by
    unfold u
    linarith only [hv,hy,hd]
  have hq := mul_le_mul (pow_le_pow_left₀ hh.le h1 3) (pow_le_pow_left₀ hx.le h2 (p-2))
    (by positivity) (by positivity)
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,Nat.cast_ofNat] at hq
  have hw := mul_le_mul_of_nonneg_right hq (exp_pos (5.89*d)).le
  apply hw.trans
  calc
    _ = 12^3 * edge p^(p-2) * exp (3*u+↑(p-2)*v+5.89*d) := by
      rw [exp_add,exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr he)

end Patterns.Density.Peak
