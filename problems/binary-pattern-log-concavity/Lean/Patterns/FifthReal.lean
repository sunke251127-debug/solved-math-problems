import Patterns.FifthWinners
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The positive root in the length variable

After the septic threshold the adjacent difference has exactly one
positive real root X in x = n − 12. Its ceiling gives the least
minimizing integer length. The endpoint convention at an integer
root retains both neighboring lengths.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology Classical

variable {t z x : ℝ}

theorem continuous_length (u : ℝ) : Continuous (fun x => R x u) := by
  suffices ∀ s : List Horner.Row, Continuous (fun x => Horner.sum s x u) from this rows
  intro s
  induction s with
  | nil => exact continuous_const
  | cons a s ih => exact continuous_const.add (continuous_id.mul ih)

theorem real_unique (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    ∃! x : ℝ, 0 < x ∧ R x (1/z) = 0 := by
  have hz' := ht.trans hz
  obtain ⟨n,hn,hr⟩ := negative_somewhere ht he hz 12
  have hl : 0 < R 11 (1/z) := (short (by norm_num) le_rfl).trans_le
    ((strict (by norm_num)).monotoneOn (by simp) (show 0 ≤ 1/z by positivity) (by positivity))
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' hn' (continuous_length (1/z)).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hr.le,hl.le⟩)
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  refine ⟨a,⟨hpos,h⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  rcases lt_trichotomy b a with h'|h'|h'
  · exact ((later (by positivity) hb h' hb'.le).ne h).elim
  · exact h'
  · exact ((later (by positivity) hpos h' h.le).ne hb').elim

/-- Only the supercritical restriction of this function is used. -/
def X (z : ℝ) : ℝ :=
  if h : ∃ x : ℝ, 0 < x ∧ R x (1/z) = 0 then h.choose else 0

theorem X_spec (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    0 < X z ∧ R (X z) (1/z) = 0 := by
  have h := (real_unique ht he hz).exists
  rw [X,dif_pos h]
  exact h.choose_spec

theorem X_sign (ht : 0 < t) (he : septic t = 0) (hz : t < z) (hx : 0 < x) :
    (0 < R x (1/z) ↔ x < X z) ∧ (R x (1/z) < 0 ↔ X z < x) := by
  have hz' := ht.trans hz
  obtain ⟨hp,hs⟩ := X_spec ht he hz
  rcases lt_trichotomy x (X z) with h|rfl|h
  · have ha : 0 < R x (1/z) :=
      lt_of_not_ge fun e => (later (by positivity) hx h e).ne hs
    exact ⟨iff_of_true ha h,iff_of_false ha.not_gt h.not_gt⟩
  · rw [hs]
    simp
  · have ha := later (by positivity) hp h hs.le
    exact ⟨iff_of_false ha.not_gt h.not_gt,iff_of_true ha h⟩

theorem X_lower (ht : 0 < t) (he : septic t = 0) (hz : t < z) : 11 < X z := by
  have hz' := ht.trans hz
  apply (X_sign ht he hz (by norm_num : (0:ℝ) < 11)).1.mp
  exact (short (by norm_num) le_rfl).trans_le
    ((strict (by norm_num)).monotoneOn (by simp) (show 0 ≤ 1/z by positivity) (by positivity))

theorem X_anti (ht : 0 < t) (he : septic t = 0) : StrictAntiOn X (Ioi t) := by
  intro z hz w hw hl
  obtain ⟨hp,hs⟩ := X_spec ht he hz
  have hz' : 0 < z := ht.trans hz
  have hw' := hz'.trans hl
  exact (X_sign ht he hw hp).2.mp ((strict hp.le (show 0 ≤ 1/w by positivity)
    (show 0 ≤ 1/z by positivity) (div_lt_div_of_pos_left one_pos hz' hl)).trans_eq hs)

theorem X_at_switch (ht : 0 < t) (he : septic t = 0) (i : ℕ) :
    X (switch i) = ((i+12:ℕ):ℝ) :=
  (real_unique ht he (switch_gt ht he i)).unique
    (X_spec ht he (switch_gt ht he i)) ⟨by positivity,(switch_spec i).2⟩

theorem ceiling (ht : 0 < t) (he : septic t = 0) {i : ℕ} (hi : z ∈ band i) :
    ⌈X z⌉₊ = i+12 := by
  have hz := (switch_gt ht he i).trans_le hi.1
  rw [Nat.ceil_eq_iff (by omega)]
  constructor
  · cases i with
    | zero => norm_num; exact X_lower ht he hz
    | succ i =>
      have hl := X_anti ht he (show z ∈ Ioi t from hz)
        (show switch i ∈ Ioi t from switch_gt ht he i) (hi.2 i (by omega))
      rwa [X_at_switch ht he i] at hl
  · rw [← X_at_switch ht he]
    exact (X_anti ht he).antitoneOn (switch_gt ht he i) hz hi.1

theorem rounding {Z : ℝ} (w : Family Z) (ht : 0 < t) (he : septic t = 0)
    (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2) (hz : t < w.z)
    (n : ℕ) :
    n ∈ winners w ↔ n = 12 + ⌈X w.z⌉₊ ∨
      n = 13 + ⌈X w.z⌉₊ ∧ X w.z = (⌈X w.z⌉₊ : ℝ) := by
  obtain ⟨i,hi,_⟩ := (partition ht he).mpr hz
  have h : X w.z = ((i+12:ℕ):ℝ) ↔ w.z = switch i := by
    rw [← X_at_switch ht he i]
    exact ⟨(X_anti ht he).injOn hz (switch_gt ht he i),congrArg X⟩
  rw [winners_iff w hb hs hp hi,ceiling ht he hi,h]
  exact or_congr (by omega) (and_congr (by omega) Iff.rfl)

end Patterns.Weighted.Fifth.Steps
