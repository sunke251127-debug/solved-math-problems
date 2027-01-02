import Patterns.ScoreThreeLengths

/-!
# Decreasing failure thresholds converge to the first-order endpoint

The same sequence applies to cutoffs two and three. At a threshold
the corresponding length is still safe. The next one fails strictly.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis Joint Filter Topology

variable {d : Track} {K i j : ℕ} {W z : ℝ}

theorem eligible_word (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i : ℕ) :
    Eligible d.param K (d.word i) :=
  ⟨hk,d,d.offset+i,d.word_placed i,all_allowed hd i⟩

def cut (hd : d.base = true) (i : ℕ) :=
  ((eligible_word hd (Or.inr rfl) i).threshold.exists).choose

theorem cut_spec (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i : ℕ) :
    Threshold d.param K (d.word i) (cut hd i) := by
  have ht : Threshold d.param 3 (d.word i) (cut hd i) :=
    ((eligible_word hd (Or.inr rfl) i).threshold.exists).choose_spec
  refine ⟨ht.1,fun z hz => ?_⟩
  obtain ⟨hl,hr⟩ := (d.word_placed i).signs hk hz
  obtain ⟨hl',hr'⟩ := (d.word_placed i).signs (Or.inr rfl) hz
  rw [hl,hr,← hl',← hr']
  exact ht.2 z hz

theorem cut_contact (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i : ℕ) :
    contact d.param K (d.word i) (cut hd i) := by
  obtain ⟨ht,h⟩ := cut_spec hd hk i
  exact (h _ ht.le).1.mpr rfl

theorem cut_gt (hd : d.base = true) (hw : 0 < W) (he : firstCoeff d.param 3 W = 0)
    (i : ℕ) : W < cut hd i := by
  have h := cut_contact hd (Or.inr rfl) i
  have ht := (cut_spec hd (Or.inr rfl) i).1
  exact (coeff_sign d.param_pos (by decide) hw he ht.le).2.mp
    (forced d.param_pos (by decide : 1 ≤ 3) ht.le h.1 h.2.1 rfl h.2.2.le).2.2.2

theorem cut_decreases (hd : d.base = true) : StrictAnti (cut hd) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have ht := (cut_spec hd (Or.inr rfl) i).1
  exact ((cut_spec hd (Or.inr rfl) (i+1)).2 _ ht.le).2.mp
    (step_failure hd (Or.inr rfl) ht.le (Or.inl (cut_contact hd (Or.inr rfl) i)))

theorem cut_limit (hd : d.base = true) (hw : 0 < W) (he : firstCoeff d.param 3 W = 0) :
    Tendsto (cut hd) atTop (𝓝 W) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i => ha.trans (cut_gt hd hw he i))
  intro b hb
  have hz := (hw.trans hb).le
  have hn : b ∉ cap d.param 3 := fun hc =>
    ((coeff_sign d.param_pos (by decide) hw he hz).2.mpr hb).not_ge hc.2
  obtain ⟨i,hi⟩ := exists_failure hd (Or.inr rfl) hz hn
  have ht := ((cut_spec hd (Or.inr rfl) i).2 _ hz).2.mp hi
  filter_upwards [eventually_ge_atTop i] with j hj
  exact ((cut_decreases hd).antitone hj).trans_lt ht

theorem length_cut (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) :
    failureAt d.param K (d.word i).n z ↔ cut hd i < z := by
  rw [polynomial_test hd hk hz,← ((d.word_placed i).signs hk hz).2]
  exact ((cut_spec hd hk i).2 _ hz).2

theorem first_at_cut (hd : d.base = true) (hk : K = 2 ∨ K = 3) (i n : ℕ) :
    failureAt d.param K n (cut hd i) ↔ (d.word i).n < n := by
  have ht := (cut_spec hd hk i).1
  rw [length_iff hd hk ht.le]
  constructor
  · rintro ⟨j,rfl,h⟩
    have hj := ((cut_spec hd hk j).2 _ ht.le).2.mp h
    have hij : i < j := lt_of_not_ge fun hv => hj.not_ge ((cut_decreases hd).antitone hv)
    simp only [word,center]
    omega
  intro hn
  let j := n-(d.origin+d.offset)
  have hh : i < j ∧ n = (d.word j).n := by
    simp only [word,center,j] at hn ⊢
    omega
  exact ⟨j,hh.2,((cut_spec hd hk j).2 _ ht.le).2.mpr (cut_decreases hd hh.1)⟩

end Patterns.Weighted.ScoreThree.Track
