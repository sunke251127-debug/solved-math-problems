import TrineList

/-! The set of nonidentity actions on shapes with ternary terminals starts repeating at order eleven. Every positive period is divisible by eight. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r d p : ℕ} {b m e : Bool}

theorem ray_step (l : 11≤k) (u : p%8=0) :
    Ray (k+p) v n q m s ↔ Ray k v n q m s := by
  have a : (9≤k+p ∧ (k+p)%8=1) ↔ 9≤k ∧ k%8=1 := by omega
  have c : (14≤k+p ∧ (k+p)%8=6) ↔ 14≤k ∧ k%8=6 := by omega
  have f : (18≤k+p ∧ (k+p)%8=2) ↔ 18≤k ∧ k%8=2 := by omega
  have comb (i j : ℕ) (x : Prop)
      (h : (i≤k+p ∧ (k+p)%8=j) ↔ i≤k ∧ k%8=j) :
      (i≤k+p ∧ (k+p)%8=j ∧ x) ↔ i≤k ∧ k%8=j ∧ x :=
    and_assoc.symm.trans ((and_congr_left' h).trans and_assoc)
  unfold Ray
  rw [comb _ _ _ a,comb _ _ _ c,comb _ _ _ f]

theorem ray_periods (h : 0<p) :
    (∀ k, d≤k → ∀ v n q m s, Ray (k+p) v n q m s ↔ Ray k v n q m s) ↔
      11≤d ∧ 8 ∣ p := by
  constructor
  · intro w
    have x (k : ℕ) (b : d≤k) : (18≤k+p ∧ (k+p)%8=2) ↔ 18≤k ∧ k%8=2 := by
      simpa [Ray] using w k b 2 0 4 false true
    have y := x (8*d+18) (by omega)
    have z : p%8=0 := by omega
    refine ⟨?_,by omega⟩
    by_contra! l
    have := x 10 (by omega)
    omega
  rintro ⟨l,u⟩ k y v n q m s
  exact ray_step (by omega) (by omega)

theorem action_periods (h : 0<p) (x : 1≤d) :
    (∀ k, d≤k → ∀ m s, Reached (k+p) m s ↔ Reached k m s) ↔
      11≤d ∧ 8 ∣ p := by
  constructor
  · intro w
    have z (k : ℕ) (b : d≤k) := (nontrivial_iff (by omega : 1≤k+p)).symm.trans
      ((w k b false true).trans (nontrivial_iff (x.trans b)))
    have l (k : ℕ) (b : d≤k) := (nontrivial_iff (by omega : 1≤k+p)).symm.trans
      ((w k b true false).trans (nontrivial_iff (x.trans b)))
    have y := l (8*d+9) (by omega)
    simp at y
    have f : p%8=0 := by omega
    refine ⟨?_,by omega⟩
    by_contra! n
    have r := z 10 (by omega)
    simp at r
    omega
  rintro ⟨l,u⟩ k b m s
  rw [nontrivial_iff (by omega : 1≤k+p),nontrivial_iff (x.trans b)]
  have e : (k+p)%8=k%8 := by omega
  have i : (14≤k+p ∧ ((k+p)%8=6 ∨ (k+p)%8=2)) ↔
      14≤k ∧ (k%8=6 ∨ k%8=2) := by omega
  have y : (14≤k+p ∧ ((k+p)%8=6 ∨ (k+p)%8=2) ∧ s=true) ↔
      14≤k ∧ (k%8=6 ∨ k%8=2) ∧ s=true :=
    and_assoc.symm.trans ((and_congr_left' i).trans and_assoc)
  rw [y,e]
  simp [show 9≤k by omega,show 9≤k+p by omega]

end Ternary

end Hex.Honey
