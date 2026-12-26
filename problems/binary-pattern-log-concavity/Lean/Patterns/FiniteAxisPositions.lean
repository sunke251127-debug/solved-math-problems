import Patterns.FiniteAxisCount

/-!
# The ordered finite returns approach the true ones from the left

Only the returns tagged by a fixed bound M are compared. The exact
cardinality theorem gives surjectivity after each genuine return has
been approximated inside its own preceding gap.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

variable {P K M : ℕ} {U t ε : ℝ}

theorem near_return (hp : 1 ≤ P) (hk : 1 ≤ K) (he : 0 < ε)
    (ht : t ∈ genuine P K M U) :
    ∀ᶠ N in atTop, ∃ s ∈ marks P K M N U, s ∈ Ioc (t-ε) t ∧
      ∀ u ∈ genuine P K M U, s ≤ u → t ≤ u := by
  obtain ⟨ht,hv,x,hx,hxt,hf,hh⟩ := ht
  have hempty : ∀ y ∈ Icc x (t-ε), y ∉ valid P K := by
    intro y hy hv'
    rcases hy.1.eq_or_lt with rfl|hl
    · exact passes hp hk hv' M hf
    exact hh ⟨hl,hy.2.trans_lt (sub_lt_self _ he)⟩ hv'
  obtain ⟨L,hL⟩ := cover hp hk isCompact_Icc (fun _ h => hx.trans h.1) hempty
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop L] with N hn hl
  obtain ⟨s,hs,hxs,hst,_⟩ := next_mark hp hk hn hx hxt ht hf (passes hp hk hv N)
  exact ⟨s,hs,⟨lt_of_not_ge fun h => hs.2.1 (extend_failure hl (hL s ⟨hxs.le,h⟩)),hst⟩,
    fun u hu hsu => le_of_not_gt fun hut => hh ⟨hxs.trans_le hsu,hut⟩ hu.2.1⟩

theorem positions (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (U : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ f : ℝ → ℝ, BijOn f (genuine P K M U) (marks P K M N U) ∧
      StrictMonoOn f (genuine P K M U) ∧ ∀ t ∈ genuine P K M U, f t ∈ Ioc (t-ε) t := by
  classical
  have hs := (genuine_finite_le hp hk (le_refl M) U).1
  have hall : ∀ᶠ N in atTop, ∀ t ∈ genuine P K M U, ∃ s ∈ marks P K M N U,
      s ∈ Ioc (t-ε) t ∧ ∀ u ∈ genuine P K M U, s ≤ u → t ≤ u :=
    (eventually_all_finite hs).mpr fun _ ht => near_return hp hk he ht
  filter_upwards [eventually_ge_atTop M,exact_count hp hk M U,hall] with N hl hc h
  choose! f hf using h
  have hm : MapsTo f (genuine P K M U) (marks P K M N U) := fun _ ht => (hf _ ht).1
  have hi : StrictMonoOn f (genuine P K M U) := by
    intro t ht u hu htu
    exact lt_of_not_ge fun h' => htu.not_ge
      ((hf u hu).2.2 t ht (h'.trans (hf t ht).2.1.2))
  have him : f '' genuine P K M U = marks P K M N U := by
    apply eq_of_subset_of_ncard_le hm.image_subset _ (marks_finite hp hk hl U)
    rw [hi.injOn.ncard_image,hc]
  exact ⟨f,⟨hm,hi.injOn,him.ge⟩,hi,fun t ht => (hf t ht).2.1⟩

end Patterns.Weighted.FiniteAxis
