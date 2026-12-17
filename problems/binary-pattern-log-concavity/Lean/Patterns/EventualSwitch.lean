import Patterns.EventualOrder

/-! At each minimum pattern length there is exactly one first odd score
where the critical endpoint ceases to be included. -/

noncomputable section
open Filter
namespace Patterns.Weighted.Eventual
open Low Family

def FirstOpen (P J : ℕ) : Prop :=
  J%2 = 1 ∧ ∀ {j : ℕ} {t : ℝ}, Critical j t → (0 < criterion P j t ↔ j < J)

theorem critical_exists {j : ℕ} (ho : j%2=1) : ∃! t : ℝ, Critical j t := by
  obtain ⟨t,⟨ht,he⟩,uniq⟩ := oddGap_root ho (le_refl (0:ℝ)) (by unfold scale; positivity)
  exact ⟨t,⟨ho,ht,he⟩,fun u h => uniq u ⟨h.pos,h.eq⟩⟩

variable {P J L j K : ℕ} {t Z : ℝ}

theorem Critical.unique (h : Critical j t) {u : ℝ} (g : Critical j u) : t=u :=
  (critical_exists h.odd).unique h g

theorem FirstOpen.unique (h : FirstOpen P J) (g : FirstOpen P L) : J=L := by
  obtain ⟨t,ht⟩ := (critical_exists h.1).exists
  obtain ⟨u,hu⟩ := (critical_exists g.1).exists
  have a := (h.2 ht).symm.trans (g.2 ht)
  have b := (h.2 hu).symm.trans (g.2 hu)
  omega

theorem first_open (P : ℕ) : ∃! J : ℕ, FirstOpen P J := by
  classical
  let bad (j : ℕ) := ∃ t, Critical j t ∧ ¬ 0 < criterion P j t
  have exists_bad : ∃ j, bad j := by
    obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (3*((P:ℝ)+3)*quotient (3/4)))
    obtain ⟨t,ht⟩ := (critical_exists (by omega : (2*k+1)%2=1)).exists
    refine ⟨2*k+1,t,ht,?_⟩
    rw [ht.criterion_iff]
    apply not_lt_of_ge
    apply le_of_lt
    apply ht.above
    rw [← Real.exp_lt_exp,Real.exp_log (by positivity)]
    push_cast
    linarith
  let k := Nat.find exists_bad
  have hb : bad k := Nat.find_spec exists_bad
  obtain ⟨u,hu,hn⟩ := hb
  have h : FirstOpen P k := by
    refine ⟨hu.odd,?_⟩
    intro j t ht
    constructor
    · intro hc
      rw [ht.criterion_iff] at hc
      rw [hu.criterion_iff] at hn
      by_contra! hkj
      rcases hkj.eq_or_lt with e|e
      · subst j
        rw [ht.unique hu] at hc
        exact hn hc
      · exact hn ((hu.threshold_lt ht e).trans hc)
    · intro hj
      by_contra ht'
      exact hj.not_ge (Nat.find_min' exists_bad (show bad j from ⟨t,ht,ht'⟩))
  exact ⟨k,h,fun _ g => g.unique h⟩

theorem first_open_of_adjacent (ho : j%2=1)
    (a : ∀ {t : ℝ}, 0 < t → oddGap j t = 0 → 0 < criterion P j t)
    (b : ∀ {t : ℝ}, 0 < t → oddGap (j+2) t = 0 → criterion P (j+2) t < 0) :
    FirstOpen P (j+2) := by
  obtain ⟨J,h⟩ := (first_open P).exists
  obtain ⟨t,ht⟩ := (critical_exists ho).exists
  obtain ⟨u,hu⟩ := (critical_exists (by omega : (j+2)%2=1)).exists
  have h₁ := (h.2 ht).mp (a ht.pos ht.eq)
  have h₂ : J ≤ j+2 := le_of_not_gt (fun h' => (b hu.pos hu.eq).not_gt ((h.2 hu).mpr h'))
  have h₃ := h.1
  rwa [show j+2=J by omega]

theorem FirstOpen.passes_iff (h : FirstOpen P J) (hp : 1 ≤ P)
    (ht : Critical j t) (hz : 0 ≤ Z) :
    passes P j Z ↔ Z < (P:ℝ)^2*t ∨ (Z=(P:ℝ)^2*t ∧ j < J) := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  have ho := ht.odd
  have hj : 1 ≤ j := by omega
  unfold passes
  dsimp only
  rw [mul_comm ((P:ℝ)^2) t,← div_lt_iff₀ (by positivity : 0 < (P:ℝ)^2),
    ← div_eq_iff (by positivity : (P:ℝ)^2 ≠ 0)]
  rcases lt_trichotomy (Z/(P:ℝ)^2) t with e|e|e
  · have a := ht.eq.symm.trans_lt (oddGap_strict hj (by positivity) e)
    exact iff_of_true (Or.inl a) (Or.inl e)
  · rw [e,ht.eq,h.2 ht]
    simp
  · have a := (oddGap_strict hj ht.pos.le e).trans_eq ht.eq
    simp [a.not_gt,a.ne,e.not_gt,e.ne']

theorem FirstOpen.columns (h : FirstOpen P J) (hp : 1 ≤ P) (hz : 0 ≤ Z)
    (hk : 1 ≤ K) (hj : K ≤ j) (hu : j ≤ K+1) (ht : Critical j t)
    {l : ℝ} (hl : l ≤ Z) :
    (∀ (w : Family Z) (k : ℕ), P ≤ w.a+w.b → l ≤ w.z → K ≤ k →
      ∀ᶠ n : ℕ in atTop, 0 < w.words n k ∧ 0 < w.gap false n k) ↔
        Z < (P:ℝ)^2*t ∨ (Z=(P:ℝ)^2*t ∧ j < J) :=
  (columns_iff hp hz hk hj hu ht.odd hl).trans (h.passes_iff hp ht hz)

end Patterns.Weighted.Eventual
