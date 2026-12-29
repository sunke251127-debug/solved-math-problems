import PulseGaps
import PulseWeights

/-! Symmetric form of the second variation. The diagonal vanishes.
Folding the two positions yields a positive pair coefficient. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

def kern (n i j : ℕ) :=
  U (min i j)*F (max i j-min i j)*U (n-max i j)

theorem kern_symm (n i j : ℕ) : kern n i j=kern n j i := by
  rw [kern,kern,min_comm,max_comm]

theorem kern_order (n : ℕ) (b : i≤j) : kern n i j=U i*F (j-i)*U (n-j) := by
  rw [kern,min_eq_left b,max_eq_right b]

theorem kern_zero (n i : ℕ) : kern n i i=0 := by
  rw [kern_order n le_rfl,Nat.sub_self,show F 0=0 from rfl]
  ring

theorem kern_back (x : i≤n) (y : j≤n) : kern n (n-i) (n-j)=kern n i j := by
  rw [kern,kern,show min (n-i) (n-j)=n-max i j by omega,
    show max (n-i) (n-j)=n-min i j by omega,
    show n-min i j-(n-max i j)=max i j-min i j by omega,
    show n-(n-min i j)=min i j by omega]
  ring

theorem kern_other (x : i≤n) (y : j≤n) : kern n (n-i) j=kern n i (n-j) := by
  have w := kern_back x (Nat.sub_le n j)
  rw [Nat.sub_sub_self y] at w
  exact w

theorem kern_impact_left (e : a≤b) (s : 2*b≤n) :
    kern n a (n-b)-kern n a b=impact n a b := by
  have y := pulse_swap a (b-a) (n-2*b)
  rw [show a+(b-a)=b by omega,show b+(n-2*b)=n-b by omega,
    show b-a+(n-2*b)=n-b-a by omega] at y
  rw [kern_order n (show a≤n-b by omega),kern_order n e,Nat.sub_sub_self (by omega),
    impact_order n e]
  linear_combination U a*y

theorem kern_impact (x : 2*a≤n) (y : 2*b≤n) :
    kern n a (n-b)-kern n a b=impact n a b := by
  rcases le_total a b with e|e
  · exact kern_impact_left e y
  rw [← kern_other (by omega : a≤n) (by omega : b≤n),kern_symm n (n-a),kern_symm n a b,
    impact_symm n a b]
  exact kern_impact_left e x

end Hex.Honey.Radial
