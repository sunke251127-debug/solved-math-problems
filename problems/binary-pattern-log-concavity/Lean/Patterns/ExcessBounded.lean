import Patterns.ExcessFixed

/-!
# All bounded excesses and arbitrary positive weights

The excess may vary from one center to the next. A finite
subsequence test gives a uniform eventual upper bound and a
necessary and sufficient condition for attaining the limit.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Filter Topology Set

variable {c : ℕ → Center} {z : ℕ → ℝ} {M m : ℕ} {e : Bool} {b : ℝ}

theorem fixed_upper (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (ha : ∀ i, excess (c i)=m) (hb : HermiteRate.peak e < b) :
    ∀ᶠ i in atTop, loss (c i) (z i) < b := by
  rcases lt_or_ge m 3 with hm|hm
  · exact Eventually.of_forall fun i =>
      (small (hp i) (hz i) ((ha i).trans_lt hm)).trans ((HermiteRate.peak_pos e).trans hb)
  have hu := upper hk (rows_near c) (degrees_near c)
    (x:=fun i => parameter (c i) (z i)) (fun i => param_pos _ (hz i)) hm hb
  filter_upwards [fixed_eq hk hp hz he hm ha,hu] with i h hi
  exact h.trans_lt hi

theorem band (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (hm : ∀ i, excess (c i) ≤ M) (hb : HermiteRate.peak e < b) :
    ∀ᶠ i in atTop, loss (c i) (z i) < b := by
  apply by_index (finite_Iic M) (fun i => excess (c i)) hm
  intro m _ u hu ha
  exact fixed_upper (c:=c ∘ u) (z:=z ∘ u) (hk.comp hu.tendsto_atTop)
    (fun i => hp (u i)) (fun i => hz (u i)) (fun i => he (u i)) ha hb

theorem special_ge (h : HermiteRate.special e m) : 3 ≤ m := by
  obtain ⟨d,_,rfl⟩ := HermiteRate.special_iff.mp h
  exact HermiteRate.index_ge e d

theorem fixed_necessary (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (ha : ∀ i, excess (c i)=m)
    (hl : Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e))) :
    HermiteRate.special e m ∧ Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) := by
  rcases lt_or_ge m 3 with hm|hm
  · obtain ⟨i,hi⟩ := (hl.eventually_const_lt (HermiteRate.peak_pos e)).exists
    exact (hi.asymm (small (hp i) (hz i) ((ha i).trans_lt hm))).elim
  exact (fixed_iff hk hp hz he hm ha).mp hl

theorem band_iff (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=e)
    (hm : ∀ i, excess (c i) ≤ M) :
    Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e)) ↔
      (∀ᶠ i in atTop, HermiteRate.special e (excess (c i))) ∧
      Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) := by
  constructor
  · intro hl
    have hs : ∀ U ∈ 𝓝 (0:ℝ), ∀ᶠ i in atTop,
        HermiteRate.special e (excess (c i)) ∧ ((c i).k:ℝ)/z i ∈ U := by
      intro U hU
      apply by_index (finite_Iic M) (fun i => excess (c i)) hm
      intro m _ u hu ha
      have hv := hu.tendsto_atTop
      obtain ⟨hw,ht⟩ := fixed_necessary (c:=c ∘ u) (z:=z ∘ u) (hk.comp hv)
        (fun i => hp (u i)) (fun i => hz (u i)) (fun i => he (u i)) ha (hl.comp hv)
      filter_upwards [ht.eventually (eventually_of_mem hU (fun y hy => show y ∈ U from hy))] with i hi
      exact ⟨(ha i).symm ▸ hw,hi⟩
    exact ⟨(hs univ univ_mem).mono (fun _ h => h.1),
      tendsto_def.2 fun U hU => (hs U hU).mono fun _ h => h.2⟩
  rintro ⟨hs,hl⟩
  refine tendsto_def.2 fun U hU => ?_
  change ∀ᶠ i in atTop, loss (c i) (z i) ∈ U
  apply by_index (finite_Iic M) (fun i => excess (c i)) hm
  intro m _ u hu ha
  have hv := hu.tendsto_atTop
  obtain ⟨i,hi⟩ := (hv.eventually hs).exists
  have hw : HermiteRate.special e m := ha i ▸ hi
  have ht := (fixed_iff (c:=c ∘ u) (z:=z ∘ u) (hk.comp hv)
    (fun i => hp (u i)) (fun i => hz (u i)) (fun i => he (u i)) (special_ge hw) ha).mpr
      ⟨hw,hl.comp hv⟩
  exact ht.eventually (eventually_of_mem hU (fun y hy => show y ∈ U from hy))

end Patterns.Weighted.Excess
