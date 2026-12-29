import WordMass
import SmallRoot

/-! Normalize the zero-specialization by diagonalizing the transition
for an empty site. A positive site acts by a rank-one correction. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Charge
variable {x y : Vec ℝ} {z : ℝ}

theorem vector (a : x.a=y.a) (b : x.b=y.b) : x=y := by
  cases x;cases y;congr

def times (z : ℝ) (v : Vec ℝ) : Vec ℝ := ⟨z*v.a,z*v.b⟩
def ground : Vec ℝ := ⟨-1,1⟩
def ones : Vec ℝ := ⟨1,1⟩
def charge (d : ℕ) : ℝ := 1-1/2^d
def kick (r : ℝ) (v : Vec ℝ) : Vec ℝ :=
  let e := σ*r*(v.a+τ*v.b)
  ⟨v.a+e,q*v.b-τ*e⟩
def view (v : Vec ℝ) : Vec ℝ :=
  ⟨v.a+(3-τ)*v.b/2,v.b/2-τ*(v.a+3*v.b/2)⟩

theorem times_twice (x y : ℝ) (v : Vec ℝ) :
    times x (times y v)=times (x*y) v := by apply vector <;> simp [times,mul_assoc]

theorem kick_times (x r : ℝ) (v : Vec ℝ) :
    kick r (times x v)=times x (kick r v) := by
  apply vector <;> simp [kick,times] <;> ring

theorem view_ground : view ground=times ((1-τ)/2) ones := by
  apply vector <;> simp [view,ground,times,ones] <;> ring

theorem view_sum (v : Vec ℝ) :
    σ*((view v).a+τ*(view v).b)=τ*(v.a+3*v.b/2) := by
  have a : (view v).a+τ*(view v).b=(1-q)*(v.a+3*v.b/2) := by
    unfold view
    rw [← tau_sq]
    ring
  rw [a,← mul_assoc,sigma_eq]

theorem view_end (v : Vec ℝ) :
    (view v).a-(view v).b=(1+τ)*finish v 0 := by simp [view,finish];ring

theorem paid (d : ℕ) : (2:ℝ)^d*(1-charge d)=1 := by
  rw [charge,sub_sub_cancel]
  field_simp

theorem initial (d : ℕ) : grow d ground (0:ℝ)=seed d 0 := by
  have y : 1≤2^d := Nat.two_pow_pos d
  have z : 1≤3*2^(d+1) := by rw [pow_succ];omega
  apply vector <;> norm_num [grow,stride,gain,seed,ground,Nat.cast_sub y,Nat.cast_sub z] <;>
    rw [pow_succ] <;> ring

theorem view_next (d : ℕ) (v : Vec ℝ) :
    times (4*2^d) (kick (charge d) (view v))=times τ (view (grow d v 0)) := by
  have h : σ*charge d*((view v).a+τ*(view v).b)=charge d*(τ*(v.a+3*v.b/2)) := by
    rw [mul_comm σ,mul_assoc,view_sum]
  have p : 1≤2^d := Nat.two_pow_pos d
  have y := tau_eq
  rw [← tau_sq] at y
  have u : (2:ℝ)^d*charge d=2^d-1 := by linarith [paid d]
  apply vector <;> simp only [kick,times,h] <;>
    simp only [view,grow,stride,gain,Nat.cast_sub p,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,← tau_sq]
  · linear_combination ((4*v.a+6*v.b)*2^d)*y + (4*v.a*τ+6*v.b*τ)*u
  · linear_combination -((4*v.a+6*v.b)*2^d*τ)*y - (4*v.a*τ^2+6*v.b*τ^2)*u

end
end Hex.Honey.Low
