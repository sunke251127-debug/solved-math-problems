import Mathlib.Topology.Sequences
import Patterns.ExcessHigh
import Patterns.ExcessSingular

/-!
# Two reductions used to make the asymptotic statements uniform

We may fix an index from a finite set and then pass to a limit
of the positive scaling parameter. The subsequence statements
use no hypotheses on monotonicity of that parameter.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Set

variable {k r : ℕ → ℕ} {x : ℕ → ℝ}

theorem extraction {p : ℕ → Prop} (h : ¬∀ᶠ i in atTop, p i) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, ¬p (u i) := by
  apply extraction_of_frequently_atTop (P:=fun i => ¬p i)
  rw [Filter.Frequently]
  exact fun hh => h (hh.mono fun _ he => not_not.mp he)

theorem Near.comp (hr : Near k r) (u : ℕ → ℕ) : Near (k ∘ u) (r ∘ u) := by
  obtain ⟨C,hC⟩ := hr
  exact ⟨C,fun i => hC (u i)⟩

theorem alternative (hp : ∀ i, 0 < x i) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (Tendsto (x ∘ u) atTop atTop ∨
      ∃ a : ℝ, 0 ≤ a ∧ Tendsto (x ∘ u) atTop (𝓝 a)) := by
  by_cases h : Tendsto x atTop atTop
  · exact ⟨id,strictMono_id,.inl h⟩
  have ht : ∃ U : ℝ, ¬∀ᶠ i in atTop, U ≤ x i := by
    by_contra hh
    exact h (tendsto_atTop.2 fun U => Classical.byContradiction fun hu => hh ⟨U,hu⟩)
  obtain ⟨U,hU⟩ := ht
  have hf : ∃ᶠ i in atTop, x i ∈ Icc 0 U := by
    rw [Filter.Frequently]
    intro he
    exact hU (he.mono fun i hi => (lt_of_not_ge fun hu => hi ⟨(hp i).le,hu⟩).le)
  obtain ⟨a,ha,u,hu,hl⟩ := isCompact_Icc.tendsto_subseq' hf
  exact ⟨u,hu,.inr ⟨a,ha.1,hl⟩⟩

theorem by_scale {p : ℕ → Prop} (hp : ∀ i, 0 < x i)
    (he : ∀ u : ℕ → ℕ, StrictMono u →
      (Tendsto (x ∘ u) atTop atTop ∨ ∃ a : ℝ, 0 ≤ a ∧ Tendsto (x ∘ u) atTop (𝓝 a)) →
      ∀ᶠ i in atTop, p (u i)) : ∀ᶠ i in atTop, p i := by
  by_contra hh
  obtain ⟨v,hv,hb⟩ := extraction hh
  obtain ⟨u,hu,hl⟩ := alternative (x:=x ∘ v) (fun i => hp (v i))
  obtain ⟨i,hi⟩ := (he (v ∘ u) (hv.comp hu) hl).exists
  exact hb (u i) hi

theorem by_index {α : Type} {s : Set α} (hs : s.Finite) (f : ℕ → α)
    (hf : ∀ i, f i ∈ s) {p : ℕ → Prop}
    (he : ∀ m ∈ s, ∀ u : ℕ → ℕ, StrictMono u → (∀ i, f (u i) = m) →
      ∀ᶠ i in atTop, p (u i)) : ∀ᶠ i in atTop, p i := by
  have hu : ∀ᶠ i in atTop, ∀ m ∈ s, f i = m → p i := by
    apply (eventually_all_finite hs).mpr
    intro m hm
    by_contra hh
    obtain ⟨u,hv,hb⟩ := extraction hh
    have hc : ∀ i, f (u i) = m := fun i => Classical.byContradiction fun hi => hb i (fun ha => (hi ha).elim)
    obtain ⟨i,hi⟩ := (he m hm u hv hc).exists
    exact hb i (fun _ => hi)
  exact hu.mono fun i hi => hi (f i) (hf i) rfl

end Patterns.Weighted.Excess
