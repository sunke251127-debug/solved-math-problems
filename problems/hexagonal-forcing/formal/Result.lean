import Lower
import Vary

namespace Hex

/-! End-to-end order-theoretic claims and the arithmetic of the two bounds.
The embedding of the units in the hexagonal lattice is a separate proof. -/
open Finset

namespace Modules

theorem exact_count {U J W : Type} [Fintype U] [Fintype J] [Fintype W] (L : Link U J W) :
    Lower (valid L) (2*Fintype.card U+Fintype.card J+Fintype.card W) ∧
    Upper (valid L) (2*Fintype.card U+Fintype.card J+Fintype.card W) := by
  have h : Fintype.card (Slot U J W) = 2*Fintype.card U+Fintype.card J+Fintype.card W := by
    simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool];omega
  rw [← h]
  exact ⟨lower L,upper L⟩

def chain (n r : ℕ) : Link (Fin (n+1)) (Fin (n+1+r)) (Fin n) where
  atUnit := fun i => if lt : i.val < n+1 then ⟨i.val,lt⟩ else ⟨0,Nat.succ_pos _⟩
  before := Fin.castSucc
  after := Fin.succ

/-- Each large unit starts with 22 cells, r additional pairs cost 9 each.
Insert n four-terminal units, 13 cells each. -/
def cells (n r : ℕ) := 22*(n+1)+9*r+13*n

theorem chain_exact (n r : ℕ) :
    Lower (valid (chain n r)) (4*n+3+r) ∧ Upper (valid (chain n r)) (4*n+3+r) := by
  have h := exact_count (chain n r)
  simp only [Fintype.card_fin] at h
  rw [show 2*(n+1)+(n+1+r)+n=4*n+3+r by omega] at h
  exact h

theorem chain_size (n r : ℕ) (hr : r<4) :
    cells n r = sizeFormula (4*n+3+r) := by
  have := ceil_formula (show 3 ≤ 4*n+3+r by omega)
  unfold cells
  omega

theorem achievability (k : ℕ) (hk : 3 ≤ k) :
    ∃ n r : ℕ, r<4 ∧ k=4*n+3+r ∧ cells n r = sizeFormula k ∧
      Lower (valid (chain n r)) k ∧ Upper (valid (chain n r)) k := by
  let n := (k-3)/4
  let r := (k-3)%4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have eq : k=4*n+3+r := by unfold n r; omega
  exact ⟨n,r,hr,eq,(chain_size n r hr).trans (congrArg sizeFormula eq.symm),
    by simpa only [← eq] using chain_exact n r⟩
end Modules

theorem minimum_from_data {C V T : Type} [DecidableEq C] [DecidableEq V]
    [Fintype C] [Fintype T] [Nonempty C] {r : V → V → Prop}
    (P : Certificate C V T r) {k : ℕ} (hk : 3 ≤ k) (lo : Lower (OrderStates r) k) :
    ∃ n j, j<4 ∧ Modules.cells n j ≤ P.area ∧ Modules.cells n j = sizeFormula k ∧
       Lower (Modules.valid (Modules.chain n j)) k ∧ Upper (Modules.valid (Modules.chain n j)) k := by
  obtain ⟨n,j,hj,_,a,b,c⟩ := Modules.achievability _ hk
  exact ⟨n,j,hj,a.le.trans (P.lower hk lo),a,b,c⟩

theorem first_failure :
    (∀ k : ℕ, 2 ≤ k → k < 7 → sizeFormula k = 9*k-5) ∧
    sizeFormula 7 = 57 ∧
    ∀ k : ℕ, 7 ≤ k → sizeFormula k < 9*k-5 := by
  refine ⟨?_,by decide,?_⟩
  · intro k a b
    unfold sizeFormula
    split_ifs <;> omega
  · intro k hk
    have := ceil_formula (show 3 ≤ k by omega)
    omega

end Hex
