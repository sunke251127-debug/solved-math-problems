import Patterns.FiniteAxisMarks

/-!
# Compute the marks using only rational samples and finite contacts

For each failing rational sample, take the first later passing
contact through length N if there is one before the horizon.
Different samples can select the same contact.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set

def selected (A B : Set ℝ) := {t ∈ B | ∃ a ∈ A, IsLeast (B ∩ Ioi a) t}

variable {P K M N : ℕ} {U x t : ℝ} {f : ℝ → ℚ}

theorem marks_eq (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N)
    (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t)) :
    marks P K M N U = selected (negative P K M f) (positive P K N U) := by
  ext t
  constructor
  · intro ht
    have ht' := marks_subset hp hk hl ht
    obtain ⟨_,he,x,hx,hxt,hfx,hh⟩ := ht
    obtain ⟨s,hs,hst,hfs,hprev⟩ :=
      first_failure hp hk hf hx hxt hfx (mt (extend_failure hl) he)
    refine ⟨ht',_,⟨s,⟨hs,hfs⟩,rfl⟩,⟨ht',hst⟩,?_⟩
    rintro b ⟨hb,hsb⟩
    have hxb : x < b := lt_of_not_ge fun h =>
      (hprev b h (mt (extend_failure hl) hb.2.2)).asymm hsb
    exact le_of_not_gt fun h => hb.2.2 (hh b ⟨hxb,h⟩)
  rintro ⟨ht,x,hx,hmin⟩
  obtain ⟨hx',hf'⟩ := negative_mem hf hx
  refine ⟨ht.2.1,ht.2.2,x,hx',hmin.1.2,hf',?_⟩
  intro z hz
  by_contra he
  obtain ⟨u,hu,hxu,huz,hue⟩ := last_success hp hk hx' hz.1 (extend_failure hl hf') he
  have hut := huz.trans_lt hz.2
  exact hut.not_ge (hmin.2 ⟨⟨hu,hut.le.trans ht.2.1,hue⟩,hxu⟩)

theorem selected_le (A B : Set ℝ) (ha : A.Finite) :
    (selected A B).ncard ≤ A.ncard := by
  classical
  have h : ∀ t ∈ selected A B, ∃ x ∈ A, IsLeast (B ∩ Ioi x) t := fun _ ht => ht.2
  choose! g hg using h
  apply ncard_le_ncard_of_injOn g (fun _ ht => (hg _ ht).1) _ ha
  intro t ht u hu he
  have hl := (hg t ht).2
  rw [he] at hl
  exact hl.unique (hg u hu).2

theorem marks_bound (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) (U : ℝ) :
    (marks P K M N U).ncard ≤ 24*M^3*(2*M+1) := by
  obtain ⟨f,hf⟩ := probes hp hk M
  rw [marks_eq hp hk hl hf]
  refine (selected_le _ _ (negative_finite hp hk M f)).trans ?_
  let S := {t ∈ cuts P K M | boundedFailure P K M (f t)}
  have hs : S ⊆ cuts P K M := fun _ ht => ht.1
  have ht := cuts_finite hp hk M
  exact (ncard_image_le (s:=S) (f:=fun t => (f t:ℝ)) (ht.subset hs)).trans
    ((ncard_le_ncard hs ht).trans (cuts_count hp hk M))

end Patterns.Weighted.FiniteAxis
