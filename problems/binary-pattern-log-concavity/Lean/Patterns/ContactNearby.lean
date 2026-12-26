import Patterns.ContactFinite

/-!
# Which parameters must leave every finite set near a valid point?

Off the first-order root and finite contacts, there is a strict
neighborhood test at all lengths for every bound on p and k. In
particular, at a transcendental valid weight, any nearby failure
must leave every such rectangle. No global cover is assumed.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

variable {P K : ℕ} {t : ℝ}

theorem strict_box (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (hn : ¬∃ c, contact P K c t) (N : ℕ) :
    ∀ᶠ z in 𝓝 t, ∀ c : Center, c.fits P K → c.n ≤ N → 0 < c.row z c.k →
      reference P K z < c.gap z := by
  have h : ∀ᶠ z in 𝓝 t, ∀ c ∈ box P K N, 0 < c.row z c.k →
      reference P K z < c.gap z := by
    apply (eventually_all_finite (box_finite P K N)).mpr
    intro c hc
    by_cases hi : 0 < c.row t c.k
    · have hl := (valid_iff hp hk ht.le).mp hv c hc.1 hi
      have he := hl.lt_of_ne fun h' => hn ⟨c,hc.1,hi,h'.symm⟩
      exact ((reference_continuousAt P K ht.le).eventually_lt
        (c.gap_continuousAt hi) he).mono fun _ hz _ => hz
    filter_upwards [lt_mem_nhds ht] with z hz hz'
    exact (hi ((c.row_transfer _ hz.le ht).2 hz')).elim
  filter_upwards [h] with z hz
  intro c hc hN hi
  by_contra! he
  exact he.not_gt (hz c (bounded_test c hp hk hc hN hi he) hi)

/-- A longer placeholder word puts every column in a finite box. -/
theorem strict_rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hv : t ∈ valid P K) (hn : ¬∃ c, contact P K c t)
    (hr : firstCoeff P (firstOddAtLeast K) t ≠ 0) (B : ℕ) :
    ∀ᶠ z in 𝓝 t, ∀ c : Center, c.fits P K → c.p ≤ B → c.k ≤ B →
      0 < c.row z c.k → reference P K z < c.gap z := by
  have hd := (valid_nonneg hp hk hv).lt_of_ne hr.symm
  obtain ⟨N,hN⟩ := uniform_strict hp hk ht hd (box_finite P K (B+2)) (fun _ h => h.1)
  filter_upwards [hN,strict_box hp hk (zero_lt_one.trans_le ht) hv hn N] with z hl hs
  intro c hc h₁ h₂ hi
  rcases le_total c.n N with h|h
  · exact hs c hc h hi
  let d := resize c (B+2) (by omega)
  have hd' : d ∈ box P K (B+2) :=
    ⟨hc,le_rfl,Nat.add_le_add_right h₁ 2,show c.k ≤ 2*(B+2) by omega⟩
  exact (hl c.n h d hd').2

theorem transcendental_rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (h : Transcendental ℚ t) (B : ℕ) :
    ∀ᶠ z in 𝓝 t, ∀ c : Center, c.fits P K → c.p ≤ B → c.k ≤ B →
      0 < c.row z c.k → reference P K z < c.gap z := by
  rcases le_or_gt 1 t with ht'|ht'
  · apply strict_rectangle hp hk ht' hv _ _ B
    · rintro ⟨_,hc⟩
      exact h (hc.algebraic hp hk ht.le)
    · exact fun he => h (algebraic hp (firstOddAtLeast_odd K) ht he)
  filter_upwards [Ioo_mem_nhds ht ht'] with z hz
  exact fun c hc _ _ hi => unit_strict hp hk ⟨hz.1.le,hz.2.le⟩ c hc hi

/-- It suffices to detect some violations arbitrarily near the point
in a bounded rectangle. A uniform detection rule is unnecessary. -/
theorem recurrent_boundary (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (B : ℕ)
    (hf : ∃ᶠ z in 𝓝 t, ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z) :
    IsAlgebraic ℚ t ∧ (firstCoeff P (firstOddAtLeast K) t = 0 ∨
      ∃ c, c.p ≤ B ∧ c.k ≤ B ∧ contact P K c t) := by
  have ha : IsAlgebraic ℚ t := by
    by_contra h
    obtain ⟨z,⟨c,hp',hk',hc,hi,he⟩,hz⟩ :=
      (hf.and_eventually (transcendental_rectangle hp hk ht hv h B)).exists
    exact he.asymm (hz c hc hp' hk' hi)
  refine ⟨ha,?_⟩
  rcases (valid_nonneg hp hk hv).eq_or_lt with he|he
  · exact .inl he.symm
  right
  have h₁ : 1 ≤ t := by
    by_contra! h
    obtain ⟨z,⟨c,_,_,hc,hi,hg⟩,hz⟩ := (hf.and_eventually (Ioo_mem_nhds ht h)).exists
    exact hg.asymm (unit_strict hp hk ⟨hz.1.le,hz.2.le⟩ c hc hi)
  obtain ⟨N,hN⟩ := uniform_strict hp hk h₁ he (box_finite P K (B+2)) (fun _ h => h.1)
  have hh : ∃ᶠ z in 𝓝 t, ∃ c ∈ box P K N, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z := by
    refine (hf.and_eventually hN).mono ?_
    rintro z ⟨⟨c,hp',hk',hc,hi,hg⟩,hz⟩
    let d := resize c (B+2) (by omega)
    have hd : d ∈ box P K (B+2) :=
      ⟨hc,le_rfl,Nat.add_le_add_right hp' 2,show c.k ≤ 2*(B+2) by omega⟩
    have hlt : c.n < N := lt_of_not_ge fun h => hg.asymm (hz c.n h d hd).2
    exact ⟨c,bounded_test c hp hk hc hlt.le hi hg.le,hp',hk',hc,hi,hg⟩
  obtain ⟨c,hc,h⟩ := (frequently_exists_finite (box_finite P K N)).mp hh
  obtain ⟨z,⟨hp',hk',_,hi,_⟩,hz⟩ := (h.and_eventually (lt_mem_nhds ht)).exists
  have hi' := (c.row_transfer _ hz.le ht).2 hi
  have hl := (valid_iff hp hk ht.le).mp hv c hc.1 hi'
  refine ⟨c,hp',hk',hc.1,hi',(hl.eq_of_not_lt ?_).symm⟩
  intro hx
  have hlt := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hi') hx
  obtain ⟨u,⟨_,_,_,_,hu⟩,hu'⟩ := (h.and_eventually hlt).exists
  exact hu.asymm hu'

end Patterns.Weighted.Joint
