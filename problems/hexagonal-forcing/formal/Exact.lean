import DiskLower
import DiskFlat
import AllSizes

/-!
Sharp value for actual finite hexagonal systems. This file states
everything in terms of cells, matching edges and maximum independent
sets in the original graph. No intermediate certificates are inputs.
-/
namespace Hex.Honey
open Finset
open scoped Classical

def Realizes (k h : ℕ) : Prop :=
  ∃ A : Finset Pt, A.card=h ∧ Flat A ∧
    (∃ M : Pt → Pt → Prop, Perfect ⟨(· ∈ A),M⟩) ∧
    ∀ n : ℕ, Witness (· ∈ A) n ↔ k ≤ n

theorem exact_sizes (k h : ℕ) :
    Realizes k h ↔ 1 ≤ k ∧ sizeFormula k ≤ h := by
  constructor
  · rintro ⟨A,rfl,f,⟨M,m⟩,y⟩
    exact World.lower ⟨A,M,f,m⟩ y
  · rintro ⟨p,t⟩
    obtain ⟨⟨S,M⟩,d,m,_,g⟩ := all_sizes k h p t
    change Disk S h at d
    obtain ⟨A,a,rfl,f⟩ := d.flat
    exact ⟨A,a,f,⟨M,m⟩,g⟩

theorem can_reach {k : ℕ} (p : 1 ≤ k) : ∃ h, Realizes k h :=
  ⟨sizeFormula k,(exact_sizes ..).mpr ⟨p,le_rfl⟩⟩

/-- A minimum defined by the original existence property.
Zero is used only for the absent case k=0. -/
noncomputable def H (k : ℕ) := if t : 1 ≤ k then Nat.find (can_reach t) else 0

theorem is_minimum {k : ℕ} (p : 1 ≤ k) :
    Realizes k (H k) ∧ ∀ h, Realizes k h → H k ≤ h := by
  rw [H,dif_pos p]
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem formula (k : ℕ) : H k=sizeFormula k := by
  by_cases p : 1 ≤ k
  · obtain ⟨a,l⟩ := is_minimum p
    exact le_antisymm (l _ ((exact_sizes ..).mpr ⟨p,le_rfl⟩)) ((exact_sizes ..).mp a).2
  have h : k=0 := by omega
  rw [h,H,dif_neg (by decide)]
  rfl

theorem main_result :
    H 1=1 ∧ H 2=13 ∧ ∀ k : ℕ, 3 ≤ k →
      H k=(35*k-14)/4 ∧ 35*k ≤ 4*H k+17 ∧ 4*H k+17 < 35*k+4 ∧
      H k+((k-3)/4)=9*k-5 ∧ H (k+4)=H k+35 := by
  refine ⟨formula 1,formula 2,fun k p => ?_⟩
  rw [formula,formula]
  have t := ceil_formula p
  exact ⟨t.1,t.2.1,t.2.2,by omega,period p⟩

theorem first_counterexample :
    (∀ k : ℕ, 2 ≤ k → k < 7 → H k=9*k-5) ∧ H 7=57 ∧
    (∀ k : ℕ, 7 ≤ k → H k < 9*k-5) ∧ Realizes 7 57 ∧ ¬Realizes 7 56 := by
  simp only [formula,exact_sizes]
  exact ⟨first_failure.1,first_failure.2.1,first_failure.2.2,by decide,by decide⟩
end Hex.Honey
