import Patterns.RayCap

/-!
# Global finiteness of contacts at bounded scores

These contacts concern the unrestricted validity set. Both the
weights and the possible witnessing centers form finite sets. No
boundedness or convergence of the sequence of weights is required.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift LocalAxis Filter Set

variable {P K J : ℕ}

theorem contact_table (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    ∃ N, ∀ z ∈ valid P K, ∀ c : Center, c.k ≤ J → contact P K c z →
      c ∈ LongPattern.list P K J N := by
  obtain ⟨N,hN⟩ := cap_retains hp hk J
  exact ⟨N,fun z hz _ hi hc =>
    contacts_in_list hp hk hz (hN z (valid_subset_cap hp hk hz)) hi hc⟩

theorem finite_ties (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    (ties P K J).Finite := by
  obtain ⟨N,hN⟩ := cap_retains hp hk J
  exact (cuts_finite hp hk N).subset fun z hz =>
    (hN z (valid_subset_cap hp hk hz.1)).cut hp hk hz

theorem finite_pairs (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    {x : ℝ × Center | x.1 ∈ valid P K ∧ x.2.k ≤ J ∧ contact P K x.2 x.1}.Finite := by
  obtain ⟨N,hN⟩ := contact_table hp hk J
  refine ((finite_ties hp hk J).prod (list_finite P K J N)).subset ?_
  rintro ⟨z,c⟩ ⟨hz,hi,hc⟩
  exact ⟨⟨hz,c,hi,hc⟩,hN z hz c hi hc⟩

theorem escape (hp : 1 ≤ P) (hk : 1 ≤ K) {f : ℕ → ℝ} {g : ℕ → Center}
    (hf : Function.Injective f)
    (hv : ∀ i, f i ∈ valid P K) (hg : ∀ i, contact P K (g i) (f i)) :
    Tendsto (fun i => (g i).k) atTop atTop := by
  refine tendsto_atTop.2 fun J => ?_
  obtain ⟨M,hM⟩ := ((finite_ties hp hk J).preimage hf.injOn).bddAbove
  filter_upwards [eventually_gt_atTop M] with i hi
  exact le_of_not_gt fun h => hi.not_ge (hM (show i ∈ f ⁻¹' (ties P K J) from
    ⟨hv i,g i,h.le,hg i⟩))

end Patterns.Weighted.Ray
