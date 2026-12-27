import FrozenPrice

/-! Two nonempty even arms have strictly more weight than the merged
arm. The linear lower bound pays for the reduction in reserved rows
as more arms are attached to a six-terminal vertex. -/
namespace Hex.Honey.Branch
open Finset
set_option autoImplicit false

theorem quarter_X {n : ℕ} (p : 0<n) : 4*(X n).on≤(X n).off := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [X,step_eq]
  simp only
  omega

theorem join_X {n m : ℕ} (u : 0<n) (v : 0<m) :
    11*(X (n+m)).off ≤ 10*(X n).off*(X m).off ∧
    11*(X (n+m)).on ≤ 10*(X n).off*(X m).on := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  clear v
  induction m with
  | zero =>
    have := quarter_X u
    rw [X,step_eq,show X 1=⟨464,112⟩ from rfl]
    simp only
    omega
  | succ m ih =>
    rw [Nat.add_succ n (m+1),X,step_eq,show X (m+1+1)=step (X (m+1)) from rfl,step_eq]
    simp only
    constructor
    · have b := Nat.add_le_add (Nat.mul_le_mul_left 400 ih.1) (Nat.mul_le_mul_left 64 ih.2)
      convert b using 1 <;> ring
    have b := Nat.add_le_add (Nat.mul_le_mul_left 96 ih.1) (Nat.mul_le_mul_left 16 ih.2)
    convert b using 1 <;> ring

private theorem accumulate {j n m : ℕ} (a : 0<n) (b : 0<m) (c : 0<j) :
    (j+1+9)*(X (n+m)).off ≤ (X n).off*((j+9)*(X m).off) := by
  have z := Nat.mul_le_mul_left (j+9) (join_X a b).1
  have e := Nat.mul_le_mul_right (X (n+m)).off
    (show 10*(j+1+9)≤(j+9)*11 by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0<10 by decide)
  rw [← mul_assoc]
  rw [← mul_assoc (j+9) 11] at z
  exact (e.trans z).trans_eq (by ring)

theorem joint_floor {β : Type} (h : β → ℕ) (S : Finset β) (a : ∀ u ∈ S, 0<h u) :
    (S.card+9)*(X (∑ u ∈ S, h u)).off ≤ 10*∏ u ∈ S, (X (h u)).off := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [X,e]
  | @insert t S i ih =>
    have x := a t (mem_insert_self _ _)
    have y : ∀ u ∈ S, 0<h u := fun u b => a u (mem_insert_of_mem b)
    rw [card_insert_of_notMem i,sum_insert i,prod_insert i]
    rcases S.eq_empty_or_nonempty with rfl|s
    · simp
    have p := sum_pos y s
    exact (accumulate x p (card_pos.mpr s)).trans
      ((Nat.mul_le_mul_left _ (ih y)).trans_eq (by ring))

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem reserve_product (m : ℕ) : 180≤floorSix (m+1)*(m+9) := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => decide
  | m+5 =>
    change 180≤13*(m+5+9)
    omega

theorem all_even (h : D.InOrder i t d)
    (g : (∑ u ∈ (D.joint i).erase t, (d u).odd.toNat)=0) :
    ∀ u ∈ (D.joint i).erase t, 0<(d u).height ∧ (d u).vec=X (d u).height := by
  intro u l
  have e := (h u l).1
  have r := single_le_sum (f:=fun u => (d u).odd.toNat) (fun _ _ => Nat.zero_le _) l
  rw [g] at r
  dsimp only at r
  unfold Mark.length at e
  have b : (d u).odd=false := by cases b : (d u).odd <;> simp [b] at r ⊢
  exact ⟨by omega,by simp [Mark.vec,b]⟩

theorem even_reply (p : t ∈ D.joint i) (z : D.InOrder i t d)
    (g : (∑ u ∈ (D.joint i).erase t, (d u).odd.toNat)=0)
    (l : floorSix (D.joint i).card ≤ (D.cold i).card) :
    18*(X (∑ u ∈ (D.joint i).erase t, (d u).height)).off ≤
      (D.reply i t (D.weights d ((D.joint i).erase t))).off := by
  let S := (D.joint i).erase t
  have a := D.all_even z g
  have y := joint_floor (fun u => (d u).height) S fun u m => (a u m).1
  have e := D.cold_product p d
  change (D.cold i).card*(∏ u ∈ S, (d u).vec.off) ≤ _ at e
  have z' : (∏ u ∈ S, (d u).vec.off) = ∏ u ∈ S, (X (d u).height).off :=
    prod_congr rfl fun u m => congrArg Vec.off (a _ m).2
  rw [z'] at e
  dsimp only at y
  have b := reserve_product S.card
  rw [show S.card+1=(D.joint i).card from card_erase_add_one p] at b
  have x := Nat.mul_le_mul_right (X (∑ u ∈ S, (d u).height)).off
    (b.trans (Nat.mul_le_mul_right _ l))
  rw [mul_assoc] at x
  have f := x.trans (Nat.mul_le_mul_left _ y)
  rw [mul_left_comm (D.cold i).card] at f
  have v := f.trans (Nat.mul_le_mul_left 10 e)
  change 18*(X (∑ u ∈ S, (d u).height)).off ≤ _
  omega

end Hex.Honey.World
