import Patterns.ThirdSwitch

/-!
# The limit of the switches

At any activity above the long-word threshold some finite gap is
strictly below its limit. The sequence cannot be decreasing at
every later step. This pins down the limit of the switch weights.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis Family Joint Low Filter Topology

variable {d : Track} {z W : ℝ} {i : ℕ}

theorem gap_limit (hd : d.base = true) (hz : 0 ≤ z) :
    Tendsto (d.G z) atTop (𝓝 (oddGap 3 (z/(d.param:ℝ)^2))) := by
  let w := shortest d.param d.param_pos z hz
  have h := w.gap_tendsto false 3 (by decide)
  rw [Axis.limit_eq (P:=d.param) (j:=3) (z:=z) w rfl rfl rfl rfl (by decide)] at h
  apply (h.comp (tendsto_add_atTop_nat (d.origin+d.offset))).congr'
  filter_upwards with i
  rw [← (d.word_placed i).gap_eq hz]
  change w.gap false (i+(d.origin+d.offset)) 3 = (d.word i).gap z
  rw [Nat.add_comm i,Nat.add_assoc]
  cases d with
  | asc => contradiction
  | desc | longer => rfl

theorem switch_gt (hd : d.base = true) (hw : 0 < W) (he : firstCoeff d.param 3 W = 0)
    (i : ℕ) : W < switch hd i :=
  (cut_gt hd hw he _).trans (cut_lt_switch hd i)

theorem past (hd : d.base = true) (hz : 0 ≤ z) (hn : firstCoeff d.param 3 z < 0)
    (N : ℕ) : ∃ j, N ≤ j ∧ d.G z j < d.G z (j+1) := by
  have ho : z ∉ cap d.param 3 := fun hc => hn.not_ge hc.2
  obtain ⟨i,hi⟩ := exists_failure hd (Or.inr rfl) hz ho
  let m := max N i
  have hg := (failure_tail hd (Or.inr rfl) hz hi (le_max_right N i)).2.2
  rw [(d.word_placed m).gap_eq hz,reference_odd (K:=3) d.param_pos hz hn.le] at hg
  by_contra! h
  have hh : ∀ j, m ≤ j → d.G z j ≤ d.G z m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (h _ ((le_max_left N i).trans hj)).trans ih
  obtain ⟨j,hj,he⟩ := ((eventually_ge_atTop m).and
    ((gap_limit hd hz).eventually_const_lt hg)).exists
  exact he.not_ge (hh j hj)

theorem switch_limit (hd : d.base = true) (hw : 0 < W) (he : firstCoeff d.param 3 W = 0) :
    Tendsto (switch hd) atTop (𝓝 W) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans (switch_gt hd hw he i)
  intro b hb
  have hz := hw.trans hb
  have hc := (coeff_sign d.param_pos (by decide) hw he hz.le).2.mpr hb
  obtain ⟨j,hj,hg⟩ := past hd hz.le hc d.start
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ht := (switch_order hd hz i).2.2.mp hg
  filter_upwards [eventually_ge_atTop i] with j h
  exact ((switch_decreases hd).antitone h).trans_lt ht

end Patterns.Weighted.ScoreThree.Track
