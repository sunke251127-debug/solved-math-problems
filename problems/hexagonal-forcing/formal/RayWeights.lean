import RayPieces

/-! Clear the common factor. The one-, two- and three-site
contributions are ordinary real polynomials in the gap powers. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y a b d e : ℕ}

def single (X Y : ℝ) := 77*(1+q)*(1+q*X*Y)+693*q*(X+Y)
def pair (X Z Y : ℝ) :=
  (1-Z)*(9*(1-q)*(1+q*X*Y)+(1-q^2)*(X+Y))
def triple (X U V Y : ℝ) :=
  (1-U)*(1-V)*((1+q)*(1+q*X*Y)+9*q*(X+Y))

theorem mono_formula (X Y : ℝ) : mono X Y=(1+q*X*Y)+τ*(X+Y) := by
  rw [mono,← tau_sq];ring

theorem mono_clean (X Y : ℝ) : 77*(1+q)*mono X Y=single X Y := by
  rw [mono_formula,single]
  have h : (1+q)*τ=9*q := by rw [tau_eq,← tau_sq];ring
  linear_combination 77*(X+Y)*h

theorem bi_clean (X Z Y : ℝ) : 77*(1+q)*σ*bi X Z Y=pair X Z Y := by
  rw [sigma_factor,bi,mono_formula,pair]
  have h : 9*(1-q)*τ=1-q^2 := by unfold τ;ring
  linear_combination (1-Z)*(X+Y)*h

theorem tri_clean (X U V Y : ℝ) : 77*(1+q)*σ^2*tri X U V Y=triple X U V Y := by
  have z : 77*(1+q)*σ^2=1+q := by rw [mul_right_comm,sigma_sq,one_mul]
  have h : (1+q)*τ=9*q := by rw [tau_eq,← tau_sq];ring
  rw [z,tri,mono_formula,triple]
  linear_combination (1-U)*(1-V)*(X+Y)*h

def two (r s u X Z Y : ℝ) :=
  r*single X (Z*Y)+s*single (X*Z) Y+u*pair X Z Y
def three (X U V Y : ℝ) :=
  4*(single X (U*V*Y)+single (X*U) (V*Y)+single (X*U*V) Y)+
  2*(pair X U (V*Y)+pair X (U*V) Y+pair (X*U) V Y)+triple X U V Y

theorem solo_out (x d y : ℕ) :
    excess (solo x d y)=8*charge d*single (q^x) (q^y) := by
  rw [raw_out solo_raw,oneTerm,← mono_clean]
  ring

theorem duo_out (x d a e y : ℕ) :
    excess (duo x d a e y)=two (8*charge d) (8*charge e) (8*charge d*charge e)
      (q^x) (q^(a+1)) (q^y) := by
  rw [raw_out duo_raw,twoTerms,two]
  simp only [oneTerm,← mono_clean,← bi_clean]
  ring

theorem trio_out (x a b y : ℕ) :
    excess (trio x a b y)=three (q^x) (q^(a+1)) (q^(b+1)) (q^y) := by
  rw [raw_out trio_raw,threeTerms,three]
  simp only [← mono_clean,← bi_clean,← tri_clean]
  ring

end
end Hex.Honey.Low
