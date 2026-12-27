import Patterns.WeightedRows

/-!
# Eliminating the two staggered products over any commutative ring

Use X,Y for the dimer variables, a,b for the ordinary steps
and c,d for the two boundary terms. These algebraic identities
are denominator-free. They take the three generating recurrences
as hypotheses and require no convergence assumptions.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign

variable {α : Type*} [CommRing α] {a b c d X Y u U L M : α}

theorem stagger (hL : L = u*(a*U+c)+X*M) (hM : M = u*(b*U+d)+Y*L) :
    (1-X*Y)*L = u*((a+X*b)*U+(c+X*d)) := by
  calc
    _ = (L-X*M)+X*(M-Y*L) := by ring
    _ = _ := by rw [sub_eq_iff_eq_add.mpr hL,sub_eq_iff_eq_add.mpr hM]; ring

theorem square (hL : L = u*(a*U+c)+X*M) (hM : M = u*(b*U+d)+Y*L)
    (hU : (1-X*Y)*U = 1+(b+Y*a)*L+u*(a+c)*d) :
    ((1-X*Y)^2-u*(a+X*b)*(b+Y*a))*U =
      (1-X*Y)*(1+u*c*d)+u*(c*(b+Y*a)+d*(a+X*b)) := by
  let J := 1-X*Y
  let A := a+X*b
  let B := b+Y*a
  change (J^2-u*A*B)*U = J*(1+u*c*d)+u*(c*B+d*A)
  calc
    _ = J*(J*U)-u*A*B*U := by ring
    _ = J*(1+u*(a+c)*d)+B*(J*L)-u*A*B*U := by
      rw [show J*U = 1+B*L+u*(a+c)*d from hU]
      ring
    _ = _ := by
      rw [show J*L = u*(A*U+(c+X*d)) from stagger hL hM]
      unfold J A B
      ring

theorem eliminate {J A B : α}
    (ha : J*a = A-X*B) (hb : J*b = B-Y*A)
    (hL : J*L = u*(A*U+(c+X*d))) (hM : J*M = u*(B*U+(d+Y*c))) :
    J^2*((2-X-Y)*U-a*L-b*M) =
      (2-X-Y)*((J^2-u*A*B)*U) - u*(A-B)^2*U -
        u*J*(a*(c+X*d)+b*(d+Y*c)) := by
  calc
    _ = J^2*(2-X-Y)*U-J*a*(J*L)-J*b*(J*M) := by ring
    _ = J^2*(2-X-Y)*U-u*((J*a)*A+(J*b)*B)*U -
        u*J*(a*(c+X*d)+b*(d+Y*c)) := by rw [hL,hM]; ring
    _ = _ := by rw [ha,hb]; ring

theorem determinant (hL : L = u*(a*U+c)+X*M) (hM : M = u*(b*U+d)+Y*L)
    (hU : (1-X*Y)*U = 1+(b+Y*a)*L+u*(a+c)*d) :
    (1-X*Y)^2*((2-X-Y)*U-a*L-b*M) =
      (2-X-Y)*((1-X*Y)*(1+u*c*d)+u*(c*(b+Y*a)+d*(a+X*b))) -
        u*((a+X*b)-(b+Y*a))^2*U -
        u*(1-X*Y)*(a*(c+X*d)+b*(d+Y*c)) := by
  have hM' := stagger hM hL
  rw [mul_comm Y X] at hM'
  rw [eliminate (a:=a) (b:=b) (by ring) (by ring) (stagger hL hM) hM',square hL hM hU]

end Patterns.Weighted.SmallSign
