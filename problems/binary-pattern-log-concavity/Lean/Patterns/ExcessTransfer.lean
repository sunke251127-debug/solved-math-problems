import Patterns.ExcessSharp
import Patterns.RecoveryTransfer

/-!
# What remains for the high-score hypothesis at minimum length three

Longer patterns and growing excess at length three are separate
issues. The bounded-excess result removes the third possibility
without an estimate on how fast word lengths can grow.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Filter Set

variable {K : ℕ}

def Growing (K : ℕ) :=
  ∀ (z : ℕ → ℝ) (c : ℕ → Center), Tendsto z atTop atTop →
    Tendsto (fun i => (c i).k) atTop atTop →
    Tendsto (fun i => excess (c i)) atTop atTop →
    (∀ i, (c i).p=1 ∧ K ≤ (c i).k ∧ 0 < (c i).row (z i) (c i).k) →
    ∀ b : ℝ, 2/3 < b → ∀ᶠ i in atTop, loss (c i) (z i) < b

theorem necessary (h : Recovery.Estimate 1 K) : Growing K := by
  intro z c hz hk _ hc b hb
  exact h z c hz hk (fun i => ⟨⟨(hc i).1.ge,(hc i).2.1⟩,(hc i).2.2⟩) b hb

theorem of_growing (h : Growing K) {c : ℕ → Center} {z : ℕ → ℝ}
    (hz : Tendsto z atTop atTop) (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hc : ∀ i, (c i).p=1 ∧ K ≤ (c i).k ∧ 0 < (c i).row (z i) (c i).k)
    {b : ℝ} (hb : 2/3 < b) : ∀ᶠ i in atTop, loss (c i) (z i) < b := by
  by_contra hh
  obtain ⟨u,hu,he⟩ := extraction hh
  have hl := hu.tendsto_atTop
  have hz' := hz.comp hl
  have hk' := hk.comp hl
  have hm := diverges (c:=c ∘ u) (z:=z ∘ u) hk' (fun i => (hc (u i)).1)
    (hz'.eventually (eventually_gt_atTop 0)) hb (fun i => le_of_not_gt (he i))
  obtain ⟨i,hi⟩ := (h (z ∘ u) (c ∘ u) hz' hk' hm (fun i => hc (u i)) b hb).exists
  exact he i hi

theorem estimate_iff (hl : Recovery.Estimate 2 K) :
    Recovery.Estimate 1 K ↔ Growing K := by
  refine ⟨necessary,?_⟩
  intro h z c hz hk hc b hb
  have hb' : 2/3 < b := hb
  change ∀ᶠ i in atTop, loss (c i) (z i) < b
  apply by_index (finite_univ (α:=Bool)) (fun i => decide ((c i).p=1)) (fun _ => mem_univ _)
  intro e _ u hu he
  have hv := hu.tendsto_atTop
  cases e
  · have hp (i : ℕ) : 2 ≤ (c (u i)).p := by
      have ha := (hc (u i)).1.1
      have hn : (c (u i)).p ≠ 1 := by
        intro hh
        have ht := he i
        simp [hh] at ht
      omega
    exact hl (z ∘ u) (c ∘ u) (hz.comp hv) (hk.comp hv)
      (fun i => ⟨⟨hp i,(hc (u i)).1.2⟩,(hc (u i)).2⟩)
      b (lt_trans (by norm_num [Recovery.edge]) hb')
  apply of_growing (c:=c ∘ u) (z:=z ∘ u) h (hz.comp hv) (hk.comp hv) _ hb'
  exact fun i => ⟨of_decide_eq_true (he i),(hc (u i)).1.2,(hc (u i)).2⟩

end Patterns.Weighted.Excess
