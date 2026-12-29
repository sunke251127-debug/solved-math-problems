import RayWord
import LightWords

/-! The lowest coefficient has an expansion over the nonempty
subsets of the positive positions. At most seven terms occur. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y a b d e : ℕ}

def mono (X Y : ℝ) := (1+τ*X)*(1+τ*Y)
def bi (X Z Y : ℝ) := mono X Y*(1-Z)
def tri (X U V Y : ℝ) := mono X Y*(1-U)*(1-V)

def oneTerm (r X Y : ℝ) := r*mono X Y
def twoTerms (r s X Z Y : ℝ) :=
  oneTerm r X (Z*Y)+oneTerm s (X*Z) Y+σ*r*s*bi X Z Y
def threeTerms (X U V Y : ℝ) :=
  (mono X (U*V*Y)+mono (X*U) (V*Y)+mono (X*U*V) Y)/2 +
  σ*(bi X U (V*Y)+bi X (U*V) Y+bi (X*U) V Y)/4 +
  σ^2*tri X U V Y/8

def raw (W : List ℕ) := delta (walk ones W)-(1-q^W.length)

theorem drift_run (v : Charge.Vec ℝ) (n : ℕ) :
    walk v (run n)=⟨v.a,q^n*v.b⟩ := drift v n

theorem solo_raw :
    raw (solo x d y)=σ*oneTerm (charge d) (q^x) (q^y) := by
  simp only [raw,solo,walk_append,walk,drift_run,List.length_append,List.length_cons,
    run_len,delta,kick,ones,oneTerm,mono,pow_add,pow_one]
  ring

theorem duo_raw :
    raw (duo x d a e y)=σ*twoTerms (charge d) (charge e) (q^x) (q^(a+1)) (q^y) := by
  simp only [raw,duo,solo,walk_append,walk,drift_run,List.length_append,List.length_cons,
    run_len,delta,kick,ones,twoTerms,oneTerm,bi,mono,pow_add,pow_one]
  rw [← tau_sq]
  ring

set_option maxHeartbeats 8000000 in
theorem trio_raw :
    raw (trio x a b y)=σ*threeTerms (q^x) (q^(a+1)) (q^(b+1)) (q^y) := by
  have h : charge 1=1/2 := by norm_num [charge]
  simp only [raw,trio,duo,solo,walk_append,walk,drift_run,List.length_append,List.length_cons,
    run_len,delta,kick,ones,h,threeTerms,tri,bi,mono,pow_add,pow_one]
  rw [← tau_sq]
  ring

theorem raw_out {W : List ℕ} {z : ℝ} (h : raw W=σ*z) :
    excess W=8*77*(1+q)*z := by
  change 8*77*(1+q)*raw W/σ=_
  rw [h]
  field_simp [sigma_pos.ne']

end
end Hex.Honey.Low
