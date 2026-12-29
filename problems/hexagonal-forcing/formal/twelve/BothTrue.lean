import SocketList

/-! Convert the earlier two true-labelled pin bounds to a pair of entries in a port sheet. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

theorem Discounts.both_true (u : Discounts R z (fun g => k-debit (g i)-debit (g j))) :
    MixedFloors R z (fun g => k-(lost (g i) true+(lost (g j) true+0))) := by
  intro g
  obtain ⟨a,rows,t,v⟩ := u g
  refine ⟨a,k-debit (g i)-debit (g j),rows,?_,v,?_⟩
  · intro l w
    exact ⟨false,(t _ w).1,(t _ w).2⟩
  have y (p q : Bool) : k-(lost p true+(lost q true+0)) ≤ k-debit p-debit q := by
    cases p <;> cases q <;> simp [lost,debit,Nat.sub_sub]
  exact y (g i) (g j)

end Hex.Honey.QuotientData
