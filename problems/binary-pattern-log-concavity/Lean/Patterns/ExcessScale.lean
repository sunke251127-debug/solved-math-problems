import Patterns.ExcessReindex

/-!
# A polynomial of bounded degree at fixed excess

Use u² for the weight and v² for the common central score.
After removing the powers of u and v, all three adjacent rows
can be evaluated at the same arguments q = 1/v² and x = v/(2u).
The normalization is exact.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

variable {u v : ℝ} {r s m n a j : ℕ}

def scaled (q : ℝ) (b j : ℕ) := (b.choose j : ℝ) * q^j

def atom (q : ℝ) (r s m j : ℕ) :=
  scaled (2*q) ((r+j)/2) j * scaled q (s+(m-j)/2) ((m-j)/2)

def normal (q x : ℝ) (r s m : ℕ) :=
  ∑ j ∈ singles m, atom q r s m j * x^j

theorem powers (hu : 0 < u) (hv : 0 < v) (i j d : ℕ) :
    u^(2*i+j) * v^(2*d+j) * (2*(v^2)⁻¹)^j * ((v^2)⁻¹)^d * (v/(2*u))^j =
      (u^2)^i := by
  calc
    _ = (u^2)^i * (v^2*(v^2)⁻¹)^d * (u*v*(2*(v^2)⁻¹)*(v/(2*u)))^j := by
      rw [pow_add,pow_add,pow_mul,pow_mul]
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [show u*v*(2*(v^2)⁻¹)*(v/(2*u))=1 by field_simp,
        mul_inv_cancel₀ (by positivity : v^2 ≠ 0),one_pow,one_pow,mul_one,mul_one]

theorem normalize_term (hu : 0 < u) (hv : 0 < v)
    (hm : m ≤ r) (hr : r%2=m%2) (hj : j ∈ singles m) :
    weight (u^2) r s m j = u^r*v^m*(atom (v^2)⁻¹ r s m j * (v/(2*u))^j) := by
  obtain ⟨hj,hp⟩ := singles_iff.mp hj
  have h := powers hu hv ((r-j)/2) j ((m-j)/2)
  rw [show 2*((r-j)/2)+j=r by omega,show 2*((m-j)/2)+j=m by omega] at h
  rw [weight,← h,atom,scaled,scaled]
  ring

theorem normalize (hu : 0 < u) (hv : 0 < v) (hm : m ≤ r) (he : 2*n = 2*a+r+2*s+m) :
    plain (u^2) s n r a = u^r*v^m*normal (v^2)⁻¹ (v/(2*u)) r s m := by
  rw [reindex _ hm he,normal,mul_sum]
  exact sum_congr rfl fun _ hj => normalize_term hu hv hm (by omega) hj

end Patterns.Weighted.Excess
