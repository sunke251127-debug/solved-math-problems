import RadialBlend

/-! The fourth-degree terms cancel in the savings. Its exact fourth difference at step 240 vanishes at every order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}
variable {a b : ℤ}

def saving (n : ℕ) := grouped n-reduced n

def intercept (n : ℕ) :=
  540 + 180*sign n - 720*(Shores.Annual.pulse 4 0 n-Shores.Annual.pulse 4 2 n) -
    640*(Shores.Annual.pulse 3 2 n-Shores.Annual.pulse 3 1 n) - 1152*(Shores.Annual.pulse 5 1 n-Shores.Annual.pulse 5 4 n)

theorem saving_formula (n : ℕ) :
    2880*saving n=quartic 0 56 (-360) (276-180*sign n) (intercept n) n := by
  have r : 2880*saving n = 15*formP n - formR n := by
    rw [saving,← formP_exact,← formR_exact]
    ring
  rw [r,formP,formR,intercept,quartic]
  ring

theorem cubic_vanish (p n : ℕ) (a b c d : ℤ) :
    tower p 4 (quartic 0 a b c d) n=0 := by
  rw [fourth_sample]
  unfold quartic
  push_cast
  ring

theorem saving_stop : Stops 60 4 saving := by
  intro n
  let poly := quartic 0 56 (-360) (276-180*sign n) (intercept n)
  have eq (i : ℕ) : 2880*saving (n+60*i)=poly (n+60*i) := by
    have e := sign_even n (30*i)
    rw [show 2*(30*i)=60*i by omega] at e
    rw [saving_formula,e]
    unfold poly intercept Shores.Annual.pulse
    rw [e,show (n+60*i)%4=n%4 by omega,show (n+60*i)%3=n%3 by omega,
      show (n+60*i)%5=n%5 by omega]
  have z : tower 60 4 poly n=0 := cubic_vanish ..
  have e := eq 0
  have l := eq 1
  simp only [mul_zero,add_zero,mul_one] at e l
  rw [fourth_sample] at z ⊢
  rw [← eq 4,← eq 3,← eq 2,← l,← e] at z
  omega

theorem diff_stop : Stops 240 4 (fun n => total grouped n-total reduced n) := by
  intro n
  have r (i : ℕ) : (n+240*i+3)%4=(n+3)%4 := by omega
  have v (i : ℕ) : (n+240*i+3)/4=(n+3)/4+60*i := by omega
  by_cases e : (n+3)%4=2
  · rw [← saving_stop ((n+3)/4)]
    apply tower_eq
    intro i
    simp only [total,r,v,e,if_true,saving]
  have z : tower 240 4 (fun _ => (0:ℤ)) n=0 := by rw [fourth_sample];simp
  rw [← z]
  apply tower_eq
  intro i
  simp only [total,r,if_neg e,sub_self]

theorem cancels (t : a+b=0) : Stops 240 4 (joint a b) := by
  have h : joint a b=blend a 0 (fun n => total grouped n-total reduced n)
      (fun _ => 0) := by
    funext n
    rw [show b= -a by omega]
    unfold joint blend
    ring
  rw [h]
  apply linear_stop _ _ diff_stop
  intro n
  rw [fourth_sample]
  simp

end Radial
end Hex.Honey
