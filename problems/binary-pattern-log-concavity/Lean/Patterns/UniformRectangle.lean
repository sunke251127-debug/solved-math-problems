import Patterns.UniformShifts
import Patterns.UniformDegree

/-!
# A rectangle inside the next diagonal entry

Use t shifts of the row index and l terms of the Pascal sum.
Both still see half of the original value. The floor bounds are
integer inequalities and do not require strict positivity of any entry.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {p q n r s a N M t l : ℕ}

theorem floor_scale (hm : 0 < M) (hp : 16*M ≤ p) :
    p ≤ (p/(8*M))*(16*M) := by
  have hi := Nat.mod_lt p (by omega : 0 < 8*M)
  have hd := Nat.mod_add_div p (8*M)
  rw [Nat.mul_comm (8*M)] at hd
  rw [show 16*M = 8*M + 8*M by omega,Nat.mul_add]
  omega

theorem width (h : p ≤ N) (M : ℕ) :
    (p/(8*M)+N/(8*M))*(4*M) ≤ N := by
  have twice (x : ℕ) (hx : x ≤ N) :
      (x/(8*M))*(4*M) + (x/(8*M))*(4*M) ≤ N := by
    rw [← Nat.mul_add,show 4*M+4*M = 8*M by omega]
    exact (Nat.div_mul_le_self x _).trans hx
  have hp := twice p h
  have hn := twice N le_rfl
  rw [Nat.add_mul]
  omega

theorem area (hm : 0 < M) (hp : 16*M ≤ p) (h : p ≤ N) (hn : n ≤ M*N) :
    n*p ≤ 256*M^3*((p/(8*M))*(N/(8*M))) := by
  calc
    _ ≤ (M*((N/(8*M))*(16*M)))*((p/(8*M))*(16*M)) :=
      Nat.mul_le_mul (hn.trans (Nat.mul_le_mul_left _ (floor_scale hm (hp.trans h))))
        (floor_scale hm hp)
    _ = _ := by ring

theorem ample {Z : ℝ} (m : Model Z) (hq : m.z = 0 ∨ q = p)
    (he : n = a + r/2*q + N) (hm : 0 < M) (hp : 16*M ≤ p)
    (h : p ≤ N) (hn : n ≤ M*N) (hd : s+r+1 ≤ 2*M) :
    (n:ℝ)*p * row m p s n r a ≤
      512*(M:ℝ)^3 * row m p (s+1) n (r+1) a := by
  let t := p/(8*M)
  let l := N/(8*M)
  have ht : t ≤ p := Nat.div_le_self _ _
  have hw : (t+l)*(4*M) ≤ N := width h M
  have hf := half m hq he (by omega) hd hw
  rw [← Nat.add_assoc a t l] at hf
  have ht' : (n:ℝ)*p ≤ 256*(M:ℝ)^3*((t:ℝ)*l) := by
    exact_mod_cast area hm hp h hn
  calc
    _ ≤ 256*(M:ℝ)^3*((t:ℝ)*l) * (2 * row m p s n r (a+t+l)) :=
      mul_le_mul ht' hf (nonnegative m _ _ _ _ _) (by positivity)
    _ = 512*(M:ℝ)^3 * ((t:ℝ)*l * row m p s n r (a+t+l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rectangle m ht s n r a l) (by positivity)

end Patterns.Weighted.Uniform
