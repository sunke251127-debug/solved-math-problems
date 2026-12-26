import Patterns.AxisSecant

/-!
# The first critical odd column

Every P has a minimum over the infinitely many odd scores. Checking
the two neighbors at a candidate root suffices. Weak signs allow at
most an adjacent tie. Strict signs certify uniqueness at that P.
No general exclusion of adjacent ties is assumed here.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter

/-- All odd first corrections are nonnegative at this activity. -/
def oddSafe (P : ℕ) : Set ℝ := {z | 0 ≤ z ∧ ∀ j : ℕ, j%2 = 1 → 0 ≤ firstCoeff P j z}

def FirstRoot (P j : ℕ) (w : ℝ) : Prop :=
  j%2 = 1 ∧ 0 < w ∧ firstCoeff P j w = 0 ∧ w ∈ oddSafe P

def SoleRoot (P j : ℕ) (w : ℝ) : Prop :=
  FirstRoot P j w ∧ ∀ k : ℕ, k%2 = 1 → k ≠ j → 0 < firstCoeff P k w

variable {P i j k : ℕ} {w z lo hi : ℝ}

theorem FirstRoot.range (hp : 1 ≤ P) (h : FirstRoot P j w) : oddSafe P = Icc 0 w := by
  obtain ⟨ho,hw,he,hs⟩ := h
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,le_of_not_gt fun e => (hz.2 j ho).not_gt
      ((coeff_sign hp (by omega) hw he hz.1).2.mpr e)⟩
  · intro hz
    exact ⟨hz.1,fun k hk => (hs.2 k hk).trans
      ((coeff_strict hp (by omega)).antitoneOn hz.1 hw.le hz.2)⟩

theorem FirstRoot.same (hp : 1 ≤ P) (h : FirstRoot P i w) (h' : FirstRoot P j z) :
    w = z := by
  have hw := h.2.2.2
  have hz := h'.2.2.2
  rw [h'.range hp] at hw
  rw [h.range hp] at hz
  exact le_antisymm hw.2 hz.2

theorem first_exists (hp : 1 ≤ P) : ∃ w j, FirstRoot P j w := by
  have roots : ∀ i : ℕ, P < i → ∃ w : ℝ, 0 < w ∧ firstCoeff P i w = 0 :=
    fun i h => ((root_iff hp (by omega : 1 ≤ i)).mpr h).exists
  choose! f hf using roots
  let i := 2*P+1
  have hi : P < i := by unfold i; omega
  have ho : i%2 = 1 := by unfold i; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 (high_scores hp (hf i hi).1.le)
  let s := (Finset.range (N+i+1)).filter fun j => P < j ∧ j%2 = 1
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi,ho⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image s f ⟨i,hmem⟩
  obtain ⟨_,hj',ho'⟩ := Finset.mem_filter.mp hj
  obtain ⟨hw,he⟩ := hf j hj'
  refine ⟨f j,j,ho',hw,he,hw.le,?_⟩
  intro k hk
  rcases le_or_gt k P with h|h
  · exact (coeff_pos_of_le hp (by omega) h hw.le).le
  rcases le_or_gt N k with hn|hn
  · exact (hN k hn _ ⟨hw.le,hm i hmem⟩).le
  have hle := hm k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h,hk⟩)
  exact (hf k h).2.ge.trans ((coeff_strict hp (by omega)).antitoneOn hw.le (hf k h).1.le hle)

/-- No third odd column can tie, and two ties must be neighbors. -/
theorem adjacent (hp : 1 ≤ P) (h : FirstRoot P i w) (h' : FirstRoot P j w)
    (hij : i < j) : j = i+2 := by
  obtain ⟨ho,hw,he,hs⟩ := h
  obtain ⟨ho',_,he',_⟩ := h'
  by_contra hn
  exact (hs.2 (i+2) (by omega)).not_gt
    (middle_neg hp (by omega) (by omega) (by omega) hw he.le he'.le)

theorem neighbors_iff (hp : 1 ≤ P) (ho : j%2 = 1) (hw : 0 < w) (he : firstCoeff P j w = 0) :
    FirstRoot P j w ↔ 0 ≤ firstCoeff P (j-2) w ∧ 0 ≤ firstCoeff P (j+2) w := by
  have hj : P < j := lt_of_not_ge fun h => (coeff_pos_of_le hp (by omega) h hw.le).ne' he
  refine ⟨fun h => ⟨h.2.2.2.2 _ (by omega),h.2.2.2.2 _ (by omega)⟩,?_⟩
  rintro ⟨hl,hr⟩
  refine ⟨ho,hw,he,hw.le,?_⟩
  intro k hk
  rcases lt_trichotomy k j with h|rfl|h
  · rcases (show k ≤ j-2 by omega).eq_or_lt with rfl|h'
    · exact hl
    · exact le_of_not_gt fun hf => hl.not_gt
        (middle_neg hp (by omega) h' (by omega) hw hf.le he.le)
  · exact he.ge
  · rcases (show j+2 ≤ k by omega).eq_or_lt with e|h'
    · exact e ▸ hr
    · exact le_of_not_gt fun hf => hr.not_gt
        (middle_neg hp (by omega) (by omega) h' hw he.le hf.le)

theorem sole_iff (hp : 1 ≤ P) (ho : j%2 = 1) (hw : 0 < w) (he : firstCoeff P j w = 0) :
    SoleRoot P j w ↔ 0 < firstCoeff P (j-2) w ∧ 0 < firstCoeff P (j+2) w := by
  have hj : P < j := lt_of_not_ge fun h => (coeff_pos_of_le hp (by omega) h hw.le).ne' he
  refine ⟨fun h => ⟨h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega)⟩,?_⟩
  rintro ⟨hl,hr⟩
  have hm := (neighbors_iff hp ho hw he).mpr ⟨hl.le,hr.le⟩
  refine ⟨hm,?_⟩
  intro k hk hn
  refine (hm.2.2.2.2 k hk).lt_of_ne ?_
  intro e
  have ht : FirstRoot P k w := ⟨hk,hw,e.symm,hm.2.2.2⟩
  rcases lt_or_gt_of_ne hn with h|h
  · have := adjacent hp ht hm h
    exact hl.ne (by rwa [show j-2=k by omega])
  · have := adjacent hp hm ht h
    exact hr.ne (by rwa [show j+2=k by omega])

/-- Four exact signs certify both a root bracket and optimality among
all odd scores, regardless of how the candidate score was selected. -/
theorem bracket (hp : 1 ≤ P) (ho : j%2 = 1) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (h₁ : 0 < firstCoeff P j lo) (h₂ : firstCoeff P j hi ≤ 0)
    (h₃ : 0 < firstCoeff P (j-2) hi) (h₄ : 0 < firstCoeff P (j+2) hi) :
    ∃ w ∈ Ioc lo hi, SoleRoot P j w := by
  have hj : P < j := lt_of_not_ge fun h => h₂.not_gt (coeff_pos_of_le hp (by omega) h hh)
  obtain ⟨w,⟨hw,he⟩,_⟩ := (root_iff hp (by omega : 1 ≤ j)).mpr hj
  have ha := (coeff_sign hp (by omega) hw he hl).1.mp h₁
  have hb : w ≤ hi := le_of_not_gt fun e => h₂.not_gt
    ((coeff_sign hp (by omega) hw he hh).1.mpr e)
  refine ⟨w,⟨ha,hb⟩,(sole_iff hp ho hw he).mpr ⟨?_,?_⟩⟩
  · exact h₃.trans_le ((coeff_strict hp (by omega)).antitoneOn hw.le hh hb)
  · exact h₄.trans_le ((coeff_strict hp (by omega)).antitoneOn hw.le hh hb)

end Patterns.Weighted.Axis
