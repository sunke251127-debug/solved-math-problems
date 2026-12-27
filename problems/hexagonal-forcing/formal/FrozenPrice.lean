import FlatMass

/-! Contracting several arms at a root frozen to inactive terminals.
The off coordinate is submultiplicative. This avoids inverting the
two matrices or treating degree-three contacts as three edges. -/
namespace Hex.Honey.Branch
open Finset
set_option autoImplicit false

theorem size_X (n : ℕ) : (X n).on≤(X n).off ∧ 0<(X n).off := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [X,step_eq]
    simp only
    omega

theorem scale_X (n : ℕ) :
    400*(X n).off≤(X (n+1)).off ∧ (X (n+1)).off≤464*(X n).off := by
  rw [X,step_eq]
  simp only
  have := size_X n
  omega

theorem total_upper (n : ℕ) : Charge.total n ≤ 64*(X n).off := by
  rw [← total,Y,Z,M,Vec.sum]
  simp only
  have := size_X n
  omega

theorem merge_X (n m : ℕ) :
    (X (n+m)).off ≤ (X n).off*(X m).off ∧
    (X (n+m)).on ≤ (X n).off*(X m).on := by
  induction m with
  | zero =>
    simp [X,e,(size_X n).1]
  | succ m ih =>
    rw [← add_assoc,X,step_eq,show X (m+1)=step (X m) from rfl,step_eq]
    simp only
    constructor
    · exact (Nat.add_le_add (Nat.mul_le_mul_left 400 ih.1)
        (Nat.mul_le_mul_left 64 ih.2)).trans_eq (by ring)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 96 ih.1)
      (Nat.mul_le_mul_left 16 ih.2)).trans_eq (by ring)

theorem off_floor (w : Mark) : 48^w.odd.toNat*(X w.height).off ≤ w.vec.off := by
  cases w with
  | mk h n =>
    cases h
    · exact le_of_eq (one_mul _)
    change 48*(X n).off≤48*(X n).off+8*(X n).on
    omega

theorem arms_floor {β : Type} (d : β → Mark) (S : Finset β) :
    48^(∑ t ∈ S, (d t).odd.toNat)*(X (∑ t ∈ S, (d t).height)).off ≤
      ∏ t ∈ S, (d t).vec.off := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [X,e]
  | @insert t S h ih =>
    rw [prod_insert h,sum_insert h,sum_insert h,pow_add]
    refine (Nat.mul_le_mul_left _ (merge_X _ _).1).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (off_floor _) ih

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem cold_product (p : t ∈ D.joint i) (d : D.Gate → Mark) :
    (D.cold i).card * (∏ u ∈ (D.joint i).erase t, (d u).vec.off) ≤
      (D.reply i t (D.weights d ((D.joint i).erase t))).off := by
  have z : D.cold i ⊆ D.rows i \ D.hot i t := by
    intro s m
    obtain ⟨h,b⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨h,fun v => b _ p (mem_filter.mp v).2⟩
  let W := (D.joint i).erase t
  have a (s) (m : s ∈ D.cold i) : D.weights d W s=∏ u ∈ W, (d u).vec.off := by
    refine prod_congr rfl fun u h => ?_
    rw [receive,D.when_cold.mpr ((mem_filter.mp m).2 _ (mem_erase.mp h).2)]
    rfl
  have e := sum_le_sum_of_subset (f:=D.weights d W) z
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  rw [reply,D.yield_cold]
  exact e

theorem frozen_floor (p : t ∈ D.joint i) (d : D.Gate → Mark) :
    (D.cold i).card * (48^(∑ u ∈ (D.joint i).erase t, (d u).odd.toNat) *
      (X (∑ u ∈ (D.joint i).erase t, (d u).height)).off) ≤
      (D.reply i t (D.weights d ((D.joint i).erase t))).off := by
  exact (Nat.mul_le_mul_left _ (arms_floor d _)).trans (D.cold_product p d)

end Hex.Honey.World
