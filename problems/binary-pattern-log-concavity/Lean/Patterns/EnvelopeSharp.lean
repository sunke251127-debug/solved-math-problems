import Patterns.EnvelopeColumns
import Patterns.WideCutoff

/-! Sharpness on every length tail, with the activity fixed at its cap. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Family

variable (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u)
include hP hu

/-- The limit as the parameter of the extra pattern tends to infinity. -/
theorem column_length_limit (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun i : ℕ =>
      let a := shortest (P+i) (by omega) u hu
      column a.model (a.correction false) K) atTop (𝓝 (scale 1 K)) := by
  let v := fun i : ℕ => shortest (P+i) (hP.trans (Nat.le_add_right _ _)) u hu
  have hg : Tendsto (fun i => mass (v i).model K ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    have hlo : (i:ℝ) ≤ mass (v i).model 1 := by
      simp [mass, v, shortest, model]
    have hm : mass (v i).model 1 ≤ mass (v i).model K := by
      induction K, hK using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (mass_step _ k)
    have hh : 1 ≤ mass (v i).model K := by
      exact le_trans (by simpa [mass] using mass_step (v i).model 0) hm
    exact (hlo.trans hm).trans (by nlinarith only [hh])
  have ht := (tendsto_const_nhds (x := ((K:ℝ)+1)*(-u)^K)).div_atTop hg
  have ha := (tendsto_const_nhds (x := scale 1 K)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add ht)
  rw [add_zero, mul_one] at ha
  exact ha.congr' (Eventually.of_forall (fun i =>
    (shortest_column (P+i) (by omega) u hu K hK).symm))

/-- Only type IV and the first two columns are needed to witness sharpness. -/
theorem envelope_witness (K : ℕ) (hK : 1 ≤ K) {x : ℝ} (hx : envelope P hP u hu K < x) :
    ∃ (v : Family u) (k : ℕ), v.base = true ∧ v.start = true ∧ P ≤ v.a+v.b ∧
      v.z = u ∧ (k = K ∨ k = K+1) ∧ column v.model (v.correction false) k < x := by
  let v := shortest P hP u hu
  rcases min_lt_iff.mp hx with h|h
  · obtain ⟨i, hi⟩ := ((column_length_limit P hP u hu K hK).eventually_lt_const h).exists
    exact ⟨shortest (P+i) (by omega) u hu,K,rfl,rfl,Nat.le_add_right _ _,rfl,Or.inl rfl,hi⟩
  rcases min_lt_iff.mp h with h|h
  · exact ⟨v,K,rfl,rfl,le_rfl,rfl,Or.inl rfl,h⟩
  · exact ⟨v,K+1,rfl,rfl,le_rfl,rfl,Or.inr rfl,h⟩

theorem envelope_fails (K : ℕ) (hK : 1 ≤ K) {x : ℝ} (hx : envelope P hP u hu K < x) :
    ∃ (v : Family u) (k : ℕ), P ≤ v.a+v.b ∧ v.z = u ∧ (k = K ∨ k = K+1) ∧
      ∀ᶠ n in atTop, 0 < v.words n k ∧ v.gap false n k < x := by
  obtain ⟨v,k,_,_,hl,hz,hk,h⟩ := envelope_witness P hP u hu K hK hx
  exact ⟨v,k,hl,hz,hk,(v.supported_eventually k).and
    ((v.gap_tendsto false k (by omega)).eventually_lt_const h)⟩

/-- Exact infimum of the limits, at a fixed arbitrary nonnegative activity. -/
theorem envelope_fixed_sInf (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ (v : Family u) (k : ℕ), P ≤ v.a+v.b ∧ v.z = u ∧
      K ≤ k ∧ x = column v.model (v.correction false) k} = envelope P hP u hu K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,shortest P hP u hu,K,le_rfl,rfl,le_rfl,rfl⟩
  · rintro _ ⟨v,k,hl,_,hk,rfl⟩
    exact v.envelope_le_column P hP u hu hl v.hz' K k hK hk
  · intro x hx
    obtain ⟨v,k,_,_,hl,hz,hk,h⟩ := envelope_witness P hP u hu K hK hx
    exact ⟨_,⟨v,k,hl,hz,by omega,rfl⟩,h⟩

theorem envelope_capped_sInf (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ (v : Family u) (k : ℕ), P ≤ v.a+v.b ∧
      K ≤ k ∧ x = column v.model (v.correction false) k} = envelope P hP u hu K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,shortest P hP u hu,K,le_rfl,le_rfl,rfl⟩
  · rintro _ ⟨v,k,hl,hk,rfl⟩
    exact v.envelope_le_column P hP u hu hl v.hz' K k hK hk
  · intro x hx
    obtain ⟨v,k,_,_,hl,_,hk,h⟩ := envelope_witness P hP u hu K hK hx
    exact ⟨_,⟨v,k,hl,by omega,rfl⟩,h⟩

end Patterns.Weighted.Family
