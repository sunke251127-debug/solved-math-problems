import SteadyBill

/-! Two complementary socket labels require only two finite dynamic programs, even for the variable-price gluing rule. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

theorem balance_duo (k : ℕ) (p q : Bool) (h : ¬(p=true ∧ q=false)) :
    k-(lost p true+(lost q false+0))≤k-1 := by
  cases p <;> cases q <;> simp [lost] at *
  omega

theorem free_floor {a : ℕ} {U : List (Row m)}
    (t : ∀ v, v ∈ decode m a) (b : Floor R a z k U=true) :
    MixedFloors R z (fun _ => k) :=
  fun _ => ⟨a,k,U,fun v e => (e (t v)).elim,b,le_rfl⟩

theorem double_floor {a : ℕ} {U V' : List (Row m)}
    (t : ∀ v, v ∈ decode m a) (b : Floor R a z (k-1) U=true)
    (e : ∀ v, v ∉ decode m z → v=i ∨ v=j)
    (u : simple R i false) (v : simple R j true) (c : Floor R z z k V'=true) :
    MixedFloors R z (fun g => k-(lost (g i) true+(lost (g j) false+0))) := by
  intro g
  by_cases h : g i=true ∧ g j=false
  · refine ⟨z,k,V',?_,c,Nat.sub_le _ _⟩
    intro p q
    rcases e _ q with rfl|rfl
    · exact ⟨false,u,h.1⟩
    exact ⟨true,v,h.2⟩
  exact ⟨a,k-1,U,fun y n => (n (t y)).elim,b,balance_duo _ _ _ h⟩

end Hex.Honey.QuotientData
