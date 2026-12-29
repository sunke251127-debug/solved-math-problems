import CutInjection
import SmallTrees

/-! Specialize the one-contact inequality without assuming regular
regions or any preselected matching. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {S : Finset D.Area} {f g : D.Block → Bool}
set_option maxHeartbeats 1000000


theorem leaves_product (c : Fintype.card D.Area=2) (n : i≠j) :
    (D.rows j).card*(D.rows i).card ≤ 2*(maxima D.A).card := by
  letI : Nonempty D.Area := ⟨i⟩
  obtain ⟨t,u,_,_⟩ := D.single_joint c n
  have h := D.contact_bound (mem_univ i) ((D.ties_all i).trans u)
  have e : ({i,j} : Finset D.Area) = univ := eq_univ_of_card _ (by simp [n,c])
  have z : univ.erase i=({j} : Finset D.Area) := by rw [← e];simp [n]
  rw [z] at h
  rw [D.global_mass]
  exact h

theorem three_product (C : Fintype.card D.Area=3) (x : D.JoinAt j i t)
    (y : D.JoinAt j r u) (d : i≠r) :
    (D.rows j).card*(D.rows r).card*(D.rows i).card ≤ 4*(maxima D.A).card := by
  letI : Nonempty D.Area := ⟨i⟩
  have e : ({i,r,j} : Finset D.Area)=univ := eq_univ_of_card _ (by simp [d,x.sep,y.sep,C])
  have z : univ.erase i=({r,j} : Finset D.Area) := by rw [← e];simp [d,x.sep]
  have h := D.contact_bound (mem_univ i) ((D.ties_all i).trans x.own)
  rw [z] at h
  have w : D.ties {r,j} r={u} := by
    apply Subset.antisymm
    · exact (D.ties_mono (subset_univ _) _).trans ((D.ties_all r).trans y.own).le
    exact singleton_subset_iff.mpr (D.in_ties.mpr ⟨by simp [y.own],j,by simp,y.sep.symm,y.joint⟩)
  have k := D.contact_bound (show r ∈ ({r,j} : Finset D.Area) by simp) w
  rw [show ({r,j} : Finset D.Area).erase r={j} by simp [y.sep]] at k
  have a := Nat.mul_le_mul_right (D.rows i).card k
  rw [mul_assoc 2] at a
  rw [D.global_mass]
  change (D.rows j).card*(D.rows r).card*(D.rows i).card ≤
    2*((D.forms {r,j}).card*(D.rows i).card) at a
  omega

end Hex.Honey.World
