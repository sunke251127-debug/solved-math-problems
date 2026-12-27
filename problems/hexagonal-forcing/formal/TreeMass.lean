import ContactTree
import StrictMargin
import ClipMass

/-! The product bound applies to the full region tree. Each
shared terminal costs a factor two per additional incidence.
Any actual cut improves the inequality strictly. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
variable (D : World)
set_option maxHeartbeats 1000000

theorem patch_product (S : Finset D.Area) (c : D.LinkedOn S)
    (z : D.excess S < S.card) :
    2*(∏ i ∈ S, (D.rows i).card) ≤ 2^S.card*(D.forms S).card ∧
    (1 < S.card → 2*(∏ i ∈ S, (D.rows i).card) < 2^S.card*(D.forms S).card) := by
  by_cases s : 1 < S.card
  · obtain ⟨i,m,t,h⟩ := D.peel_exists c z s
    have l := D.excess_drop m h
    have d : (S.erase i).card+1=S.card := card_erase_add_one m
    have k := patch_product (S.erase i) (D.keep_linked c h) (by omega)
    have w := D.contact_strict m h
    have a : 2*(∏ i ∈ S, (D.rows i).card) < 2^S.card*(D.forms S).card := by
      rw [← prod_erase_mul S _ m,← mul_assoc,← d,pow_succ]
      have b := Nat.mul_le_mul_right (D.rows i).card k.1
      rw [mul_assoc (2^(S.erase i).card)] at b
      rw [mul_assoc (2^(S.erase i).card)]
      exact lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left w (by exact Nat.two_pow_pos _))
    exact ⟨a.le,fun _ => a⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
  simp [rows]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem m

theorem tree_mass (p : 1 < Fintype.card D.Area) :
    (∏ i, (D.rows i).card) < 2^(Fintype.card D.Area-1)*(maxima D.A).card := by
  letI : Nonempty D.Area := Fintype.card_pos_iff.mp (by omega)
  have h := (D.patch_product univ D.all_linked (by rw [card_univ];have := D.excess_all;omega)).2
    (by simpa using p)
  rw [card_univ] at h
  rw [D.global_mass]
  apply (Nat.mul_lt_mul_left (by decide : 0<2)).mp
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  exact h

theorem geometric_product (h : ∀ i : D.Area, (D.sector i).Compact) (p : 1 < Fintype.card D.Area) :
    (∏ i, (maxima (D.clip i)).card) < 2^(Fintype.card D.Area-1)*(maxima D.A).card := by
  rw [prod_congr rfl (g:=fun i => (D.rows i).card) (fun i _ => (D.clip_mass (h i)).symm)]
  exact D.tree_mass p

end Hex.Honey.World
