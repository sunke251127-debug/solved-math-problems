import Patterns.ThirdSelection
import Patterns.ThirdLimit

/-!
# All minimizing indices of the IV column

The first switch weight at or below the input gives the first
minimizing index. Only its immediate successor can tie, and only
at the switch itself. The comparisons include all earlier lengths.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis Filter Topology

variable {d : Track} {z W : ℝ} {i j : ℕ}

theorem endpoint (hd : d.base = true) :
    ∃! W, 0 < W ∧ firstCoeff d.param 3 W = 0 := by
  exact (root_iff d.param_pos (by decide)).mpr (by
    cases d <;> first | contradiction | decide)

theorem outside_iff (hw : 0 < W) (he : firstCoeff d.param 3 W = 0) :
    d.Outside z ↔ W < z :=
  ⟨fun hz => (coeff_sign d.param_pos (by decide) hw he hz.1).2.mp hz.2,
    fun h => ⟨(hw.trans h).le,(coeff_sign d.param_pos (by decide) hw he (hw.trans h).le).2.mpr h⟩⟩

def FirstSwitch (hd : d.base = true) (z : ℝ) (i : ℕ) : Prop :=
  switch hd i ≤ z ∧ ∀ j, j < i → z < switch hd j

theorem has_switch (hd : d.base = true) (hz : d.Outside z) :
    ∃! i, FirstSwitch hd z i := by
  classical
  obtain ⟨w,⟨hw,he⟩,_⟩ := endpoint hd
  have hh : ∃ i, switch hd i ≤ z :=
    ((switch_limit hd hw he).eventually_le_const ((outside_iff hw he).mp hz)).exists
  refine ⟨Nat.find hh,⟨Nat.find_spec hh,fun j hj => lt_of_not_ge (Nat.find_min hh hj)⟩,?_⟩
  intro i hi
  exact le_antisymm (not_lt.mp fun hv => (hi.2 _ hv).not_ge (Nat.find_spec hh))
    (Nat.find_min' hh hi.1)

variable {hd : d.base = true}

theorem FirstSwitch.outside (h : FirstSwitch hd z i) : d.Outside z := by
  obtain ⟨w,⟨hw,he⟩,_⟩ := endpoint hd
  exact (outside_iff hw he).mpr ((switch_gt hd hw he i).trans_le h.1)

theorem first_iff :
    FirstSwitch hd z i ↔ switch hd i ≤ z ∧ (i = 0 ∨ z < switch hd (i-1)) := by
  unfold FirstSwitch
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hn => h _ (by omega)
  rintro (rfl|h) j hj
  · omega
  exact h.trans_le ((switch_decreases hd).antitone (by omega))

theorem FirstSwitch.left (h : FirstSwitch hd z i) (hj : j < d.start+i) :
    d.G z (j+1) < d.G z j := by
  have hz := h.outside.pos hd
  rcases lt_or_ge j d.start with hs|hs
  · exact earlier hd hs hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  exact (switch_order hd hz k).1.mpr (h.2 k (by omega))

theorem FirstSwitch.right (h : FirstSwitch hd z i) (hj : d.start+i < j) :
    d.G z j < d.G z (j+1) := by
  have hz := h.outside.pos hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d.start ≤ j by omega)
  exact (switch_order hd hz k).2.2.mpr ((switch_decreases hd (show i < k by omega)).trans_le h.1)

theorem FirstSwitch.middle (h : FirstSwitch hd z i) :
    d.G z (d.start+i) ≤ d.G z (d.start+i+1) :=
  le_of_not_gt fun he => h.1.not_gt ((switch_order hd (h.outside.pos hd) _).1.mp he)

theorem FirstSwitch.best (h : FirstSwitch hd z i) : d.Best z (d.start+i) := by
  intro j
  rcases le_total j (d.start+i) with hj|hj
  · have hh : ∀ k, j ≤ k → k ≤ d.start+i → d.G z k ≤ d.G z j := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih =>
        intro hk
        exact (h.left (show k < d.start+i by omega)).le.trans (ih (by omega))
    exact hh _ hj le_rfl
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rcases hj.eq_or_lt with rfl|hj
    · exact h.middle
    exact ih.trans (h.right hj).le

theorem FirstSwitch.all_best (h : FirstSwitch hd z i) (j : ℕ) :
    d.Best z j ↔ j = d.start+i ∨ j = d.start+i+1 ∧ z = switch hd i := by
  constructor
  · intro hj
    have ha : d.start+i ≤ j := le_of_not_gt fun h' => (h.left h').not_ge (hj _)
    have hb : j ≤ d.start+i+1 := by
      by_contra! ht
      have hv := h.right (show d.start+i < j-1 by omega)
      rw [Nat.sub_add_cancel (by omega)] at hv
      exact hv.not_ge (hj _)
    rcases ha.eq_or_lt with h'|h'
    · exact Or.inl h'.symm
    have he : j = d.start+i+1 := by omega
    subst j
    exact Or.inr ⟨rfl,(switch_order hd (h.outside.pos hd) i).2.1.mp
      (le_antisymm (hj _) h.middle)⟩
  rintro (rfl|⟨rfl,he⟩)
  · exact h.best
  intro k
  rw [(switch_order hd (h.outside.pos hd) i).2.1.mpr he]
  exact h.best k

end Patterns.Weighted.ScoreThree.Track
