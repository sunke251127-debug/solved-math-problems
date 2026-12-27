import Patterns.RayTop
import Patterns.SecondRows

/-!
# The first two coefficients at infinite activity

An even index has just a falling factorial. An odd index with no
boundary term has an average of p such factors. The old count expansion
supplies both moments of that average without differentiation.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Joint Filter Finset Eventual Second

def factorAt (a s n : ℕ) := atPair 0 (1/n) (falling a s)

def average (p a s n : ℕ) := (∑ i ∈ range p, factorAt (a+i+1) s n) / (p:ℝ)

def midOne (s : ℕ) (a p : ℝ) :=
  offsetSum s a + s*((p+1)/2)

def midTwo (s : ℕ) (a p : ℝ) :=
  pairs s a + (s:ℝ)*((s:ℝ)-1)*((a+((s:ℝ)-1)/2)*((p+1)/2)+(p+1)*(2*p+1)/12)

theorem term_exp (a s : ℕ) :
    CountExpansion (factorAt a s) s a 1 0 0 := by
  apply Expands.congr (Second.shift s a)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 1] with n ha hn
  exact (falling_eval a s n ha hn).symm

theorem term_coeff (a s : ℕ) :
    Expands (factorAt a s) 1 (offsetSum s a) (pairs s a) := by
  simpa only [CountExpansion,first,second,mul_one,mul_zero,zero_div,add_zero]
    using term_exp a s

theorem average_coeff {p : ℕ} (hp : 1 ≤ p) (a s : ℕ) :
    Expands (average p a s) 1 (midOne s a p) (midTwo s a p) := by
  have h := CountExpansion.monomers (s:=s) (a:=a) (m:=1) (c:=0) (e:=0) p
    (fun i => factorAt (a+i+1) s) (fun i => by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using term_exp (a+i+1) s)
  have he : (p:ℝ) ≠ 0 := (show 0 < (p:ℝ) by exact_mod_cast hp).ne'
  have hf := Expands.div_const h (p:ℝ)
  simp only [mul_one,mul_zero,add_zero,zero_add,div_self he] at hf
  have h₁ : Second.first s a p (singles p) / p = midOne s a p := by
    unfold Second.first singles midOne
    field_simp <;> ring
  have h₂ : Second.second s a p (singles p) (squares p) / p = midTwo s a p := by
    unfold Second.second singles squares midTwo
    field_simp <;> ring
  rw [h₁,h₂] at hf
  exact hf

end Patterns.Weighted.Ray
