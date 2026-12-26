import Patterns.LocalRoot
import Patterns.TurningColumns

/-!
# Uniform strictness inside the first-order cap

At a valid weight, fix a bound on the score and the length of the
extra pattern. Near the weight, any tie or failure within the cap
has bounded word length, with ties at the base point left open.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Turning Joint Axis Filter Topology Set

variable {P K B : ℕ} {t : ℝ} {c : Center}

theorem strict_column_of_pass (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (hc₀ : t ∈ cap P K)
    (hv : ColumnPass P K c t)
    (hc : c.fits P K) :
    ∀ᶠ x in around t, x.1 ∈ cap P K → x.1 ≠ t →
      reference P K x.1 < trial c x.1 x.2 := by
  rcases hc₀.2.eq_or_lt with he|he
  · have ht' := zero_lt_one.trans_le ht
    rcases (reference_le hp hk ht'.le c hc).eq_or_lt with he'|he'
    · have hh := (quotient_limit c ht'.le).symm.trans he'.symm
      obtain ⟨hb,hs,hl,hk'⟩ := active (c.atWeight t ht'.le) hp hk hc.1 hc.2 ht hh
      have htgt : Target P K c := ⟨hb,hs,hl,hk'⟩
      filter_upwards [strict_root_of_column hp hk ht' he.symm hv htgt] with x hx hm hn
      rw [cap_eq hp hk ht' he.symm] at hm
      exact hx (hm.2.lt_of_ne hn)
    have h₁ := (quotient c).joint (quotient_origin c ht'.le)
    have h₂ : Tendsto (fun x : ℝ × ℕ => reference P K x.1) (around t)
        (𝓝 (reference P K t)) := (reference_continuousAt P K ht'.le).tendsto.comp tendsto_fst
    filter_upwards [supported c ht',h₂.eventually_lt h₁ he'] with x hx hh _ _
    exact hh.trans_eq hx.2
  exact (strict_long hp hk ht he c hc).mono fun _ hh _ _ => hh.2

theorem strict_column (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (hv : t ∈ valid P K)
    (hc : c.fits P K) :
    ∀ᶠ x in around t, x.1 ∈ cap P K → x.1 ≠ t →
      reference P K x.1 < trial c x.1 x.2 :=
  strict_column_of_pass hp hk ht (valid_subset_cap hp hk hv) (column_pass hp hk hv hc) hc

theorem strict_near (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : t ∈ valid P K) (B : ℕ) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 t, z ∈ cap P K → z ≠ t →
      ∀ c : Center, c.fits P K → c.p ≤ B → c.k ≤ B → N ≤ c.n →
        0 < c.row z c.k → reference P K z < c.gap z := by
  rcases le_or_gt 1 t with ht|ht
  · let s := box P K (B+2)
    have he : ∀ᶠ x in around t, ∀ c ∈ s, x.1 ∈ cap P K → x.1 ≠ t →
        reference P K x.1 < trial c x.1 x.2 :=
      (eventually_all_finite (box_finite P K (B+2))).mpr fun _ h =>
        strict_column hp hk ht hv h.1
    obtain ⟨N,hN⟩ := Joint.rectangle (p:=fun z n => ∀ c ∈ s,
      z ∈ cap P K → z ≠ t → reference P K z < trial c z n) he
    refine ⟨N,?_⟩
    filter_upwards [hN] with z hz hc hn c hf h₁ h₂ hl _
    exact hz c.n hl (resize c (B+2) (by omega)) (in_box hf h₁ h₂) hc hn
  refine ⟨0,?_⟩
  filter_upwards [gt_mem_nhds ht] with z hz hc _ c hf _ _ _ hi
  exact unit_strict hp hk ⟨hc.1,hz.le⟩ c hf hi

theorem bounded_near (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : t ∈ valid P K) (B : ℕ) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 t, z ∈ cap P K →
      ∀ c : Center, c.p ≤ B → c.k ≤ B → fails P K c z → c ∈ box P K N := by
  obtain ⟨N,hN⟩ := strict_near hp hk hv B
  refine ⟨N,?_⟩
  filter_upwards [hN] with z hz hc c h₁ h₂ hf
  have hn : z ≠ t := by
    rintro rfl
    exact hf.2.2.not_ge ((valid_iff hp hk hv.1).mp hv _ hf.1 hf.2.1)
  have hl : c.n < N :=
    lt_of_not_ge fun h => hf.2.2.asymm (hz hc hn c hf.1 h₁ h₂ h hf.2.1)
  exact bounded_test _ hp hk hf.1 hl.le hf.2.1 hf.2.2.le

end Patterns.Weighted.LocalAxis
