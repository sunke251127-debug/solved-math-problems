import Onward
import WideWitness

/-! Meet the physical construction and the arbitrary-path reading
at the very same polynomial, with the correct position. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])

open World

theorem travel_seed {R : Type} [CommSemiring R] (z : R) (l : ℕ) :
    travel z (seed 0 z) l=after 0 z l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [travel,after,ih]

theorem whole_bill (l r : ℕ) :
    payAll (markerWord (2*(l+1)) (2*r))=recordAt l r := by
  funext j
  have z : [false,true]++List.replicate (2*r) false ≠ [] := by simp
  rw [markerWord,show 2*(l+1)=1+(2*l+1) by omega,List.replicate_add,List.replicate_add,
    List.append_assoc,List.append_assoc,show List.replicate 1 false=[false] by rfl,
    List.cons_append,List.nil_append,payAll,six_end]
  change payRest (List.replicate (2*l) false ++ ([false,true]++List.replicate (2*r) false))
    true (foldBill (blockEnd sixAtEnd) (checkAt j))=_
  rw [fold_initial,six_left,plain_first _ _ _ z,travel_seed]
  cases r with
  | zero =>
    rw [Nat.mul_zero,List.replicate_zero,List.append_nil,move_last,if_pos rfl,
      wide_step,close_emit,recordAt,moved,travel,
      show 2+4*l+5+1=height l 0 by unfold height;omega]
  | succ r =>
    have a : List.replicate (2*(r+1)) false ≠ [] := by simp
    rw [List.cons_append,List.cons_append,List.nil_append,move_inside a,if_pos rfl,wide_step,
      plain_finish,recordAt,moved,
      show 2+4*l+5+4*(r+1)+1=height l (r+1) by unfold height;omega]

end Hex.Honey.Charge

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}
variable {L M : List D.Area} {v w : D.Area}

open Charge

theorem law_at_mark (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (q : D.ExtraPath n r) {j : ℕ} (f : D.NearPosition r n j) :
    j≤n/2 ∧ frequency D.A=pattern n j := by
  have h := (D.read_station p a g q f).1
  obtain ⟨L,M,b,e,y⟩ := f
  have x := b.size
  rw [List.length_append,List.length_cons] at x
  have u : D.Traversal n (M.reverse++r::L.reverse) := by
    simpa only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
      using b.other
  have c := (D.marked_value p a g q u).2
  rw [List.length_reverse,List.length_reverse,e,show M.length=2*(n-1-j+1) by omega,
    whole_bill] at c
  exact ⟨h,c⟩

end Hex.Honey.World
