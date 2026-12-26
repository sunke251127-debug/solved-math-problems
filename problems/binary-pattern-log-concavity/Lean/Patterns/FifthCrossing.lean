import Patterns.FifthSequence

/-!
# A unique crossing at each length from 24 on

The direction of the adjacent comparison at the septic root follows
from strictness of every finite gap and convergence to the column limit.
On the other side of the root convergence forces the opposite sign
somewhere, however many initial lengths are removed.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology

variable {t z u : ℝ} {x : ℕ}

theorem early (hz : 0 < z) (hx : x < 12) : G z (x+1) < G z x := by
  have h0 := short (Nat.cast_nonneg (α:=ℝ) x) (by exact_mod_cast (show x ≤ 11 by omega))
  exact (falls_iff hz x).mpr (h0.trans_le
    ((strict (Nat.cast_nonneg x)).monotoneOn (by simp) (show 0 ≤ 1/z by positivity) (by positivity)))

theorem at_root_pos (ht : 0 < t) (he : septic t = 0) (x : ℕ) : 0 < R x (1/t) := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact (falls_iff ht 0).mp (early ht (by decide))
  by_contra! hf
  have inc (n : ℕ) (hn : x < n) : G t n < G t (n+1) := by
    exact (rises_iff ht n).mpr (later (by positivity) (by positivity)
      (by exact_mod_cast hn) hf)
  have low : ∀ n, x+1 ≤ n → G t (x+1) ≤ G t n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (inc n hn).le
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop (x+1)).and
    ((limit ht.le).eventually_lt_const (at_root ht he (x+1)))).exists
  exact hg.not_ge (low n hn)

theorem negative_somewhere (ht : 0 < t) (he : septic t = 0) (hz : t < z) (N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ R x (1/z) < 0 := by
  have hz' := ht.trans hz
  obtain ⟨i,hi,hg⟩ := ((eventually_ge_atTop N).and (past_root ht he hz)).exists
  by_contra! hf
  have high : ∀ n, i ≤ n → G z n ≤ G z i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (le_of_not_gt fun h => (hf n (hi.trans hn)).not_gt
        ((rises_iff hz' n).mp h)).trans ih
  obtain ⟨n,hn,hg'⟩ := ((eventually_ge_atTop i).and
    ((limit hz'.le).eventually_const_lt hg)).exists
  exact hg'.not_ge (high n hn)

theorem weight_order (x : ℕ) (hz : 0 < z) (hu : z < u) :
    R x (1/u) < R x (1/z) := by
  have h := hz.trans hu
  apply strict (Nat.cast_nonneg _)
  · exact (show 0 ≤ 1/u by positivity)
  · exact (show 0 ≤ 1/z by positivity)
  exact div_lt_div_of_pos_left one_pos hz hu

theorem unique (i : ℕ) :
    ∃! z : ℝ, 0 < z ∧ R ((i+12:ℕ):ℝ) (1/z) = 0 := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  have h₀ : R ((i+12:ℕ):ℝ) 0 < 0 := long (by exact_mod_cast (show 12 ≤ i+12 by omega))
  have h₁ := at_root_pos ht he (i+12)
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/t by positivity)
    (continuous _).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨h₀.le,h₁.le⟩)
  have hp : 0 < v := hv.1.lt_of_ne fun e => h₀.ne (e.symm ▸ h)
  have hw : 0 < 1/v := by positivity
  have hw' : R ((i+12:ℕ):ℝ) (1/(1/v)) = 0 := by rwa [one_div_one_div]
  refine ⟨1/v,⟨hw,hw'⟩,?_⟩
  rintro w ⟨hw₀,hw₁⟩
  rcases lt_trichotomy w (1/v) with hl|hl|hl
  · exact ((weight_order (i+12) hw₀ hl).ne (hw'.trans hw₁.symm)).elim
  · exact hl
  · exact ((weight_order (i+12) hw hl).ne (hw₁.trans hw'.symm)).elim

/-- The switch between lengths i+24 and i+25 in the original weight. -/
def switch (i : ℕ) : ℝ := Classical.choose (unique i).exists

theorem switch_spec (i : ℕ) : 0 < switch i ∧ R ((i+12:ℕ):ℝ) (1/switch i) = 0 :=
  Classical.choose_spec (unique i).exists

theorem switch_gt (ht : 0 < t) (he : septic t = 0) (i : ℕ) : t < switch i := by
  obtain ⟨hs,hs'⟩ := switch_spec i
  have h := at_root_pos ht he (i+12)
  rcases lt_trichotomy t (switch i) with h'|h'|h'
  · exact h'
  · exact (h.ne' (h'.symm ▸ hs')).elim
  · exact (h.not_ge ((weight_order _ hs h').le.trans hs'.le)).elim

theorem switch_sign (hz : 0 < z) (i : ℕ) :
    (0 < R ((i+12:ℕ):ℝ) (1/z) ↔ z < switch i) ∧
    (R ((i+12:ℕ):ℝ) (1/z) < 0 ↔ switch i < z) := by
  obtain ⟨hs,he⟩ := switch_spec i
  rcases lt_trichotomy z (switch i) with h|rfl|h
  · have hpos := he.ge.trans_lt (weight_order _ hz h)
    exact ⟨iff_of_true hpos h,iff_of_false hpos.not_gt h.not_gt⟩
  · rw [he]
    simp
  · have hneg := (weight_order _ hs h).trans_eq he
    exact ⟨iff_of_false hneg.not_gt h.not_gt,iff_of_true hneg h⟩

theorem switch_anti : StrictAnti switch := by
  intro i j hij
  obtain ⟨hs,he⟩ := switch_spec i
  apply (switch_sign hs j).2.mp
  exact later (by positivity) (by positivity) (by exact_mod_cast (show i+12 < j+12 by omega)) he.le

theorem switch_limit (ht : 0 < t) (he : septic t = 0) : Tendsto switch atTop (𝓝 t) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans (switch_gt ht he i)
  · intro b hb
    obtain ⟨n,hn,hg⟩ := negative_somewhere ht he hb 12
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hi := (switch_sign (ht.trans hb) i).2.mp hg
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (switch_anti.antitone hj).trans_lt hi

/-- At a fixed pair of neighboring lengths, smaller weights favor
the longer word, and larger weights favor the shorter one. -/
theorem adjacent (hz : 0 < z) (i : ℕ) :
    (G z (i+12+1) < G z (i+12) ↔ z < switch i) ∧
    (G z (i+12) = G z (i+12+1) ↔ z = switch i) ∧
    (G z (i+12) < G z (i+12+1) ↔ switch i < z) := by
  rw [falls_iff hz,ties_iff hz,rises_iff hz]
  refine ⟨(switch_sign hz i).1,⟨?_,?_⟩,(switch_sign hz i).2⟩
  · exact fun h => (unique i).unique ⟨hz,h⟩ (switch_spec i)
  · rintro rfl
    exact (switch_spec i).2

end Patterns.Weighted.Fifth.Steps
