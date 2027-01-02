import Patterns.ThirdMinima
import Patterns.ScoreThreeReduced

/-!
# Indexing the first failing length

Use the index in IV even if a different direction also fails at
that length. Equality at a cut is assigned to the longer side.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis Joint

def FirstFailure {d : Track} (hd : d.base = true) (z : ℝ) (i : ℕ) : Prop :=
  cut hd i < z ∧ ∀ j, j < i → z ≤ cut hd j

variable {d : Track} {hd : d.base = true} {K i j : ℕ} {z : ℝ}

theorem FirstFailure.outside (h : FirstFailure hd z i) : d.Outside z := by
  obtain ⟨w,⟨hw,he⟩,_⟩ := endpoint hd
  exact (outside_iff hw he).mpr ((cut_gt hd hw he i).trans h.1)

theorem has_first (hd : d.base = true) (hz : d.Outside z) :
    ∃! i, FirstFailure hd z i := by
  classical
  obtain ⟨j,hj⟩ := exists_failure hd (Or.inr rfl) hz.1 (hz.excluded (Or.inr rfl))
  have hh : ∃ i, cut hd i < z :=
    ⟨j,((cut_spec hd (Or.inr rfl) j).2 _ hz.1).2.mp hj⟩
  refine ⟨Nat.find hh,⟨Nat.find_spec hh,fun k hk => not_lt.mp (Nat.find_min hh hk)⟩,?_⟩
  intro i hi
  exact le_antisymm (not_lt.mp fun hv => (Nat.find_spec hh).not_ge (hi.2 _ hv))
    (Nat.find_min' hh hi.1)

theorem first_failure_iff :
    FirstFailure hd z i ↔ cut hd i < z ∧ (i = 0 ∨ z ≤ cut hd (i-1)) := by
  unfold FirstFailure
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hn => h _ (by omega)
  rintro (rfl|h) j hj
  · omega
  exact h.trans ((cut_decreases hd).antitone (by omega))

theorem FirstFailure.lengths (h : FirstFailure hd z i) (hk : K = 2 ∨ K = 3) (n : ℕ) :
    failureAt d.param K n z ↔ (d.word i).n ≤ n := by
  have hz := h.outside.1
  constructor
  · intro hf
    obtain ⟨j,rfl,hj⟩ := (length_iff hd hk hz).mp hf
    have hij : i ≤ j :=
      le_of_not_gt fun hl => (((cut_spec hd hk j).2 _ hz).2.mp hj).not_ge (h.2 _ hl)
    simp only [word,center]
    omega
  exact fun hn => length_tail d.param_pos (by omega) hz hn ((length_cut hd hk hz).mpr h.1)

theorem cut_gt_four (hd : d.base = true) (i : ℕ) : 4 < cut hd i := by
  have hp : 0 ≤ firstCoeff d.param 3 4 := by
    cases d with
    | asc => contradiction
    | desc => exact (small_iff (by norm_num)).mpr (by norm_num [small])
    | longer => exact (double_iff (by norm_num)).mpr (by norm_num [double])
  obtain ⟨w,⟨hw,he⟩,_⟩ := endpoint hd
  have h : 4 ≤ w := not_lt.mp fun hv =>
    hp.not_gt ((coeff_sign d.param_pos (by decide) hw he (by norm_num)).2.mpr hv)
  exact h.trans_lt (cut_gt hd hw he i)

end Patterns.Weighted.ScoreThree.Track
