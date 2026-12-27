import AllJoint
import ClassCount
import Mathlib.Data.Set.Card

/-! Count frequency functions themselves. A finite family exists
without a predetermined maximum exponent or a coordinate cutoff. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}


def jointSpectra (k : ℕ) : Set (ℕ → ℕ) :=
  {f | ∃ A, JointOptimal A k ∧ frequency A=f}

noncomputable def T (k : ℕ) := (jointSpectra k).ncard

theorem all_spectra_finite (k : ℕ) :
    (jointSpectra k).Finite ∧ T k ≤ Grow.N k := by
  obtain ⟨f,_,h⟩ := Grow.N_complete k
  let S := univ.image fun i => frequency (f i)
  have u : jointSpectra k ⊆ (S : Set (ℕ → ℕ)) := by
    rintro _ ⟨A,a,rfl⟩
    obtain ⟨i,w,_⟩ := (h _).mp a.1
    exact mem_image.mpr ⟨i,mem_univ _,funext fun j => (w.frequencies j).symm⟩
  refine ⟨S.finite_toSet.subset u,(Set.ncard_le_ncard u S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by simp)

theorem T_lower (p : 1≤k) : 1≤T k := by
  obtain ⟨A,a,g⟩ := J_spec p
  have h : (jointSpectra k).Nonempty := ⟨_,A,⟨a,g⟩,rfl⟩
  exact (Set.ncard_pos (all_spectra_finite k).1).mpr h

theorem T_single (p : 1≤k)
    (h : ∀ A B, JointOptimal A k → JointOptimal B k → frequency A=frequency B) :
    T k=1 := by
  obtain ⟨A,a,g⟩ := J_spec p
  have t : JointOptimal A k := ⟨a,g⟩
  have e : jointSpectra k={frequency A} := by
    ext f
    constructor
    · rintro ⟨B,b,rfl⟩
      exact h B A b t
    rintro rfl
    exact ⟨_,t,rfl⟩
  rw [T,e,Set.ncard_singleton]

theorem T_regular (p : 0<n) : T (4*n+3)=1 :=
  T_single (by omega) (fun _ _ a b => funext (joint_same p a b))

end Hex.Honey
