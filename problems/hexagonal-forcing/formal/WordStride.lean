import StripAlgebra

/-! The scalar transfer for any word of nonnegative integers. Multiplication
is kept over the natural numbers, including the nonconstant coefficient
of the first coordinate. -/
namespace Hex.Honey.Charge
open Polynomial Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

def gain (v : Vec R) (z : R) :=
  v.a*(28+92*z+124*z^2+76*z^3+16*z^4) +
  v.b*(40+112*z+144*z^2+96*z^3+24*z^4)

def grow (d : ℕ) (v : Vec R) (z : R) : Vec R :=
  ⟨(stride v z).a+↑(2^d-1 : ℕ)*gain v z,(2:R)^d*(stride v z).b⟩

def journey (z : R) : Vec R → List ℕ → Vec R
  | v, [] => v
  | v, d::L => journey z (grow d v z) L

def series (z : R) : List ℕ → R
  | [] => 0
  | d::L => finish (journey z (seed d z) L) z

noncomputable def readout (k : ℕ) (L : List ℕ) : ℕ → ℕ := (X₀^k*series X₀ L).coeff

theorem grow_zero (v : Vec R) (z : R) : grow 0 v z=stride v z := by
  simp [grow]

theorem grow_one (v : Vec R) (z : R) : grow 1 v z=wideStride v z := by
  norm_num [grow,gain,wideStride,stride]
  ring

theorem journey_append (z : R) (v : Vec R) (L W : List ℕ) :
    journey z v (L++W)=journey z (journey z v L) W := by
  induction L generalizing v with
  | nil => rfl
  | cons d L ih => simp only [List.cons_append,journey,ih]

theorem journey_zero (z : R) (v : Vec R) (n : ℕ) :
    journey z v (List.replicate n 0)=travel z v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_add,journey_append,ih,travel]
    exact grow_zero _ _

end Hex.Honey.Charge
