import Patterns.AxisPressureCompare

/-!
# Two fixed constants bound the normalized sum

For fixed weight, pattern and radius, the constants are
independent of word length. In particular no limit in the score
is needed to compute the exponential rate.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density

variable {Z : ℝ} (m : Model Z) {p : ℕ} {x : ℝ}

theorem finite_bounds (F G : ℕ → ℝ) (hf : ∀ i, 1 ≤ i → 0 < F i)
    (hg : ∀ i, 1 ≤ i → 0 < G i) (N : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i, 1 ≤ i → i ≤ N →
      (a ≤ F i ∧ a ≤ G i) ∧ (F i ≤ b ∧ G i ≤ b) := by
  induction N with
  | zero => exact ⟨1,1,one_pos,one_pos,fun i hi hi' => by omega⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    let A := min (F (n+1)) (G (n+1))
    let B := max (F (n+1)) (G (n+1))
    have hp : 0 < A := lt_min (hf _ (by omega)) (hg _ (by omega))
    refine ⟨min a A,max b B,lt_min ha hp,hb.trans_le (le_max_left _ _),?_⟩
    intro i hi hi'
    rcases hi'.eq_or_lt with rfl|ht
    · exact ⟨⟨(min_le_right a A).trans (min_le_left _ _),
        (min_le_right a A).trans (min_le_right _ _)⟩,
        (le_max_left _ _).trans (le_max_right b B),(le_max_right _ _).trans (le_max_right b B)⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h i hi (by omega)
    exact ⟨⟨(min_le_left _ _).trans h₁,(min_le_left _ _).trans h₂⟩,
      h₃.trans (le_max_left _ _),h₄.trans (le_max_left _ _)⟩

theorem bounds (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n, 1 ≤ n →
      a ≤ total m p (price p m.z x) n * x^n ∧ total m p (price p m.z x) n * x^n ≤ b := by
  let t := price p m.z x
  let F := total m p t
  let H := extra m p t
  have ht : 0 < t := price_pos hp hx h hz
  have hg := geom_pos hx h
  have hf (i : ℕ) (_ : 1 ≤ i) : 0 < F i * x^i := mul_pos (total_pos m p i ht) (pow_pos hx _)
  have hh (i : ℕ) (hi : 1 ≤ i) : 0 < H i / geom x * x^i :=
    mul_pos (div_pos (extra_pos m p hi ht) hg) (pow_pos hx _)
  obtain ⟨a,b,ha,hb,he⟩ := finite_bounds _ _ hf hh (p+1)
  have hs : Evolves p m.z t F H := evolves m p t
  have low (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ p+1) :
      solution a x i ≤ F i ∧ geom x * solution a x i ≤ H i := by
    obtain ⟨hf',hh'⟩ := (he i hi hu).1
    exact ⟨(div_le_iff₀ (pow_pos hx i)).mpr hf',
      (le_div_iff₀' hg).mp ((div_le_iff₀ (pow_pos hx i)).mpr hh')⟩
  have up (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ p+1) :
      F i ≤ solution b x i ∧ H i ≤ geom x * solution b x i := by
    obtain ⟨hf',hh'⟩ := (he i hi hu).2
    exact ⟨(le_div_iff₀ (pow_pos hx i)).mpr hf',
      (div_le_iff₀' hg).mp ((le_div_iff₀ (pow_pos hx i)).mpr hh')⟩
  refine ⟨a,b,ha,hb,fun n hn => ?_⟩
  exact ⟨(div_le_iff₀ (pow_pos hx n)).mp
      (((solution_step hp hx h hz a).compare hs hz.le ht.le low n hn).1),
    (le_div_iff₀ (pow_pos hx n)).mp
      ((hs.compare (solution_step hp hx h hz b) hz.le ht.le up n hn).1)⟩

end Patterns.Weighted.AxisPressure
