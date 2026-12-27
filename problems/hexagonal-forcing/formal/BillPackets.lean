import BillStep
import OpenSums
import Mathlib.Algebra.Polynomial.Coeff

/-! Expand small histograms into bills, with the port fees added
back before the entries are sorted. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])


def off : Flag := (false,false)
def can : Flag := (false,true)
def lit : Flag := (true,true)

def packet (a b : Flag) (m : ℕ) : Poly → List Bill
  | [] => []
  | n::p => List.replicate n (a,b,m) ++ packet a b (m+1) p

structure Strip (R : Type) where
  c : R
  s : R
  t : R

def blockEnd (h : Strip Poly) : List Bill :=
  orderedBills (packet off off 0 h.c ++ packet can can 1 h.s ++ packet lit lit 1 h.t)

def blockInside (h : Strip Poly) : List Bill :=
  orderedBills (packet off off 0 h.c ++ packet off can 1 h.s ++ packet off lit 1 h.t ++
    packet can off 1 h.s ++ packet lit off 1 h.t)

def tally {R : Type} [CommSemiring R] (z : R) (h : Strip Poly) : Strip R :=
  ⟨assess z h.c,assess z h.s,assess z h.t⟩

def linkPay {R : Type} [CommSemiring R] (z : R) (y t : Flag) :=
  if y.1=t.1 then z^(if y.2 ∧ t.2 then (1:ℕ) else 0) else 0

def billWeight {R : Type} [CommSemiring R] (z : R) (v : Strip R) (x : Flag) :=
  v.c*linkPay z off x+v.s*linkPay z can x+v.t*linkPay z lit x

noncomputable def meter (v : Strip ℕ[X]) (j : ℕ) : Rate := fun x m =>
  (X₀^(m-x.2.toNat) * billWeight X₀ v x).coeff j

def checkAt (j : ℕ) : Rate := fun _ m => if m=j then 1 else 0

def combined (F : Rate) (t : Flag) (n : ℕ) (a : Bill) :=
  if a.2.1.1=t.1 then F a.1 (stitch a.2.1 t a.2.2 n) else 0

set_option maxHeartbeats 500000 in
theorem sum_packet (a b : Flag) (m : ℕ) (p : Poly) (G : Bill → ℕ) (j : ℕ)
    (y : ℕ[X]) (h : ∀ l, G (a,b,m+l)=(X₀^l*y).coeff j) :
    ((packet a b m p).map G).sum=(assess X₀ p*y).coeff j := by
  induction p generalizing y m with
  | nil => simp [packet,assess]
  | cons n p ih =>
    have e : G (a,b,m)=y.coeff j := by simpa using h 0
    have t (l : ℕ) : G (a,b,m+1+l)=(X₀^l*(X₀*y)).coeff j := by
      rw [show m+1+l=m+(l+1) by omega,h,pow_succ,mul_assoc]
    rw [packet,List.map_append,List.sum_append,ih (m+1) (X₀*y) t,
      List.map_replicate,List.sum_replicate,e,assess,add_mul,coeff_add,
      show assess X₀ p*(X₀*y)=X₀*assess X₀ p*y by ring]
    simp [← nsmul_eq_mul]

theorem sum_initial (x t : Flag) (n j : ℕ) (p : Poly) :
    ((packet x x x.2.toNat p).map (combined (checkAt j) t n)).sum =
      (assess X₀ p*(X₀^(n-t.2.toNat)*linkPay X₀ x t)).coeff j := by
  apply sum_packet
  intro l
  by_cases e : x.1=t.1
  · simp only [combined,checkAt,linkPay,e,↓reduceIte,stitch,Nat.add_sub_cancel_left,
      ← pow_add,coeff_X_pow]
    split_ifs <;> first | rfl | omega
  simp [combined,linkPay,e]

theorem sum_inside (a b t : Flag) (n j : ℕ) (p : Poly) (v : Strip ℕ[X]) :
    ((packet a b (a.2.toNat+b.2.toNat) p).map (combined (meter v j) t n)).sum =
      (assess X₀ p*(X₀^(n-t.2.toNat)*linkPay X₀ b t*billWeight X₀ v a)).coeff j := by
  apply sum_packet
  intro l
  by_cases e : b.1=t.1
  · simp only [combined,meter,linkPay,e,↓reduceIte,stitch]
    rw [← mul_assoc (X₀^l),← mul_assoc,← pow_add,← pow_add]
    congr 3
    omega
  simp [combined,linkPay,e]

theorem sum_final (x : Flag) (j : ℕ) (p : Poly) (v : Strip ℕ[X]) :
    ((packet x x x.2.toNat p).map fun a => meter v j a.1 a.2.2).sum =
      (assess X₀ p*billWeight X₀ v x).coeff j := by
  apply sum_packet
  intro l
  simp [meter]

end Hex.Honey.Charge
