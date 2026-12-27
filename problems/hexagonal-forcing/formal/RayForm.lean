import RayWeights

/-! Separate the common length term. For three units at distinct
positions only three linear statistics and four small corrections remain. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y a b d e : ℕ}
def c₀ (n : ℕ) := 77*(1+q)*(1+q^n)
def c₁ (n : ℕ) := 9*(1-q)*(1-q^n)
def c₂ (n : ℕ) := (1+q)*(1+q^n)

def head (r u : ℝ) := 693*r*q+u*(1-q^2)
def tail (r u : ℝ) := 693*r*q-u*(1-q^2)
def gap (u : ℝ) := u*9*(1-q)

def spread (r s u X Z Y : ℝ) :=
  head r u*X + head s u*Y - gap u*Z +
  tail r u*(Z*Y)+tail s u*(Z*X)+gap u*q*(X*Y)

def A := 2781*q+4*(1-q^2)
def E := 2781*q-4*(1-q^2)
def R := 19-17*q
def S := 17-19*q
def K := 2772*q
def mix (X U V Y : ℝ) :=
  A*(X+Y)-R*(U+V)+K*(X*U+Y*V)
   -9*q*((X+Y)*(U+V))+E*(U*V*(X+Y))-S*(U*V)+S*q*(X*Y*(U+V))+R*q*(X*Y)

theorem solo_len : (solo x d y).length=x+y+1 := by simp [solo,run_len,add_assoc]
theorem duo_len : (duo x d a e y).length=x+y+(a+1)+1 := by
  rw [duo,List.length_append,run_len,List.length_cons,solo_len];omega
theorem trio_len : (trio x a b y).length=x+y+(a+1)+(b+1)+1 := by
  rw [trio,List.length_append,run_len,List.length_cons,duo_len];omega

theorem solo_form (x d y : ℕ) :
    excess (solo x d y)=8*charge d*(c₀ (solo x d y).length+693*q*(q^x+q^y)) := by
  rw [solo_out,single,c₀,solo_len,pow_add,pow_add]
  ring

theorem two_form (r s u : ℝ) (x a y : ℕ) :
    two r s u (q^x) (q^(a+1)) (q^y)=
      (r+s)*c₀ (x+y+(a+1)+1)+u*c₁ (x+y+(a+1)+1)+spread r s u (q^x) (q^(a+1)) (q^y) := by
  simp only [two,single,pair,c₀,c₁,spread,head,tail,gap,pow_add,pow_one]
  ring

theorem split_form (x a y : ℕ) :
    excess (duo x 1 a 1 y)=8*c₀ (duo x 1 a 1 y).length+2*c₁ (duo x 1 a 1 y).length+
      spread 4 4 2 (q^x) (q^(a+1)) (q^y) := by
  rw [duo_out,two_form,duo_len]
  norm_num [charge]

theorem double_form (x a y : ℕ) :
    excess (duo x 2 a 1 y)=10*c₀ (duo x 2 a 1 y).length+3*c₁ (duo x 2 a 1 y).length+
      spread 6 4 3 (q^x) (q^(a+1)) (q^y) := by
  rw [duo_out,two_form,duo_len]
  norm_num [charge]

set_option maxHeartbeats 6000000 in
theorem trio_form (x a b y : ℕ) :
    excess (trio x a b y)=12*c₀ (trio x a b y).length+6*c₁ (trio x a b y).length+
      c₂ (trio x a b y).length+mix (q^x) (q^(a+1)) (q^(b+1)) (q^y) := by
  rw [trio_out,trio_len]
  simp only [three,single,pair,triple,c₀,c₁,c₂,mix,A,E,R,S,K,pow_add,pow_one]
  ring

end
end Hex.Honey.Low
