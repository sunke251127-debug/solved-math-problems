import Patterns.EndpointQuartic
import Patterns.EndpointWeight

/-! Exact word-length tails of the exceptional third column. Above the
quartic crossing and up to 9/2, deleting an initial segment projects both
of the possible winners to the new left endpoint, whenever necessary.
One formula includes every smaller activity and either split. -/

noncomputable section
open Filter
namespace Patterns.Weighted.Threshold

variable {z : ℝ} {j : ℕ}

private theorem beyond (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (hr : 0 < step (j+1 : ℕ) z) {a b : ℕ} (ha : j+1 ≤ a) (h : a < b) :
    value a z < value b z := by
  have aux (i : ℕ) (hi : a ≤ i) : value i z < value (i+1 : ℕ) z := by
    apply (neighbor_sign i (by linarith : 0 < z)).2.2.mpr
    rcases (ha.trans hi).eq_or_lt with h'|h'
    · exact h' ▸ hr
    exact step_length (by positivity) (by exact_mod_cast h' : ((j+1 : ℕ) : ℝ) < i) hz ht hr.le
  induction b, h using Nat.le_induction with
  | base => exact aux a le_rfl
  | succ i hi ih => exact ih.trans (aux i (by omega))

private theorem projection (hz : 22/5 ≤ z) (ht : z ≤ 9/2)
    (hl : step j z ≤ 0) (hr : 0 < step (j+1 : ℕ) z) (N x : ℕ) (hx : N ≤ x) :
    let a := max N (j+1)
    value a z ≤ value x z ∧
      (value a z = value x z ↔ x = a ∨ x = j ∧ step j z = 0) := by
  dsimp only
  by_cases he : x = max N (j+1)
  · simp [he]
  by_cases h : x = j ∧ step j z = 0
  · have ha : max N (j+1) = j+1 := by omega
    rw [ha,h.1,← (double_minimum hz ht h.2).1]
    simp [h.2]
  have strict : value (max N (j+1) : ℕ) z < value x z := by
    rcases le_or_gt N (j+1) with hN|hN
    · rw [max_eq_right hN]
      rw [max_eq_right hN] at he
      rcases hl.eq_or_lt with eq|lt
      · obtain ⟨e,other⟩ := double_minimum hz ht eq
        rw [← e]
        exact other x (fun hh => h ⟨hh,eq⟩) he
      exact strict_minimum hz ht lt hr x he
    exact beyond hz ht hr (le_max_right _ _) (by omega)
  exact ⟨strict.le,iff_of_false strict.ne (not_or.mpr ⟨he,h⟩)⟩

variable {Z T : ℝ} (w : Family Z)
variable (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 1)
include hb hs hp

private theorem projected_words (ht : w.z ≤ 9/2) (hq : 0 < quartic w.z)
    (hl : step j w.z ≤ 0) (hr : 0 < step (j+1 : ℕ) w.z)
    (N n : ℕ) (hn : N ≤ n) (hi : 0 < w.words n 3) :
    let M := max N (j+7)
    w.gap false M 3 ≤ w.gap false n 3 ∧
      (w.gap false M 3 = w.gap false n 3 ↔ n = M ∨ n = j+6 ∧ step j w.z = 0) := by
  have hz := (quartic_tail w.hz hq).le
  have h : 0 < w.z := by linarith
  have h6 := (third_support w hb hs hp h n).mp hi
  obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6, by omega⟩
  dsimp only
  rw [show max N (j+7) = max (N-6) (j+1) + 6 by omega,
    (third_gap w hb hs hp h _).2,(third_gap w hb hs hp h _).2]
  simp only [Nat.add_right_cancel_iff]
  exact projection hz ht hl hr (N-6) x (by omega)

theorem third_tail (ht : w.z ≤ 9/2) (hq : 0 < quartic w.z) :
    ∃ j : ℕ, step j w.z ≤ 0 ∧ 0 < step (j+1 : ℕ) w.z ∧
      ∀ N : ℕ, let M := max N (j+7)
      0 < w.words M 3 ∧ w.gap false M 3 < boundary w.z ∧
      ∀ {T : ℝ} (v : Family T), v.base = true → v.start = true → v.a+v.b = 1 →
        v.z ≤ w.z → ∀ n : ℕ, N ≤ n → 0 < v.words n 3 →
          w.gap false M 3 ≤ v.gap false n 3 ∧
          (w.gap false M 3 = v.gap false n 3 ↔
            v.z = w.z ∧ (n = M ∨ n = j+6 ∧ step j w.z = 0)) := by
  have hz := quartic_tail w.hz hq
  have h : 0 < w.z := by linarith
  obtain ⟨j,hl,hr,_⟩ := quartic_minimum w hb hs hp hz.le ht hq
  refine ⟨j,hl,hr,?_⟩
  intro N
  let M := max N (j+7)
  have bound : w.gap false M 3 < boundary w.z := by
    obtain ⟨n,hn,hi,_,he⟩ := ((eventually_ge_atTop N).and
      (third_eventually_below w hb hs hp hq)).exists
    exact (projected_words w hb hs hp ht hq hl hr N n hn hi).1.trans_lt he
  refine ⟨(third_support w hb hs hp h M).mpr (by unfold M; omega),bound,?_⟩
  intro T v hb' hs' hp' hv n hn hi
  by_cases he : v.z = w.z
  · have hv' : 0 < v.z := he.symm ▸ h
    have h6 := (third_support v hb' hs' hp' hv' n).mp hi
    have hi' := (third_support w hb hs hp h n).mpr h6
    have eq : v.gap false n 3 = w.gap false n 3 := by
      obtain ⟨x,rfl⟩ : ∃ x, n=x+6 := ⟨n-6,by omega⟩
      rw [(third_gap v hb' hs' hp' hv' _).2,(third_gap w hb hs hp h _).2,he]
    rw [eq,he,eq_self,true_and]
    exact projected_words w hb hs hp ht hq hl hr N n hn hi'
  have lt := lt_of_le_of_ne hv he
  have strict : w.gap false M 3 < v.gap false n 3 := by
    rcases le_or_gt v.z (22/5) with hv'|hv'
    · have a := Low.oddGap_strict (by decide : 1 ≤ 3) v.hz lt
      rw [Low.third_boundary,Low.third_boundary] at a
      exact (bound.trans a).trans (Low.third_strict v hb' hs' hp' hv' n hi)
    have vp : 0 < v.z := by linarith
    have h6 := (third_support v hb' hs' hp' vp n).mp hi
    rcases h6.eq_or_lt with hn6|hn6
    · subst n
      have e := (third_gap v hb' hs' hp' vp 0).2
      norm_num [value,numerator] at e
      rw [e]
      apply bound.trans
      have h₁ : 0 ≤ 4*w.z^3/(1+2*w.z)^2 := by positivity
      unfold boundary
      linarith
    exact (projected_words w hb hs hp ht hq hl hr N n hn
      ((third_support w hb hs hp h n).mpr h6)).1.trans_lt
        (third_strict_anti v w hb' hs' hp' hb hs hp lt n hn6)
  exact ⟨strict.le, iff_of_false strict.ne fun t => he t.1⟩

end Patterns.Weighted.Threshold
