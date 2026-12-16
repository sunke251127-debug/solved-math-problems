import Patterns.OpenLimits
import Patterns.WindowWords

/-! All descending extras of length at least P+2. The lower hit
weight is allowed to be positive, with no upper bound on length. -/

noncomputable section
namespace Patterns.Weighted.Switch

structure Band where
  P : ℕ
  hp : 1 ≤ P
  l : ℝ
  u : ℝ
  hl : 0 ≤ l
  hlu : l ≤ u
  hu : u ≤ 1

namespace Band
variable (q : Band)

def member (w : Family) : Prop :=
  w.base=true ∧ w.start=true ∧ q.P ≤ w.a+w.b ∧ q.l ≤ w.z ∧ w.z ≤ q.u

def endpoint := q.u/(q.P:ℝ)^2

def best (k : ℕ) := min (baseline k) (upperCol k q.endpoint)

def pick (p : ℕ) (h : q.P ≤ p) : Family :=
  ⟨true,true,p,0,q.hp.trans h,q.u,q.hl.trans q.hlu,q.hu⟩

theorem pick_mem (p : ℕ) (h : q.P ≤ p) : q.member (q.pick p h) :=
  ⟨rfl,rfl,h,q.hlu,le_rfl⟩

theorem pick_value (p : ℕ) (h : q.P ≤ p) :
    (q.pick p h).effective = q.u/(p:ℝ)^2 := by
  simp [pick,Family.effective,Family.model]

theorem effective_bound (w : Family) (hw : q.member w) :
    w.effective ≤ q.endpoint := by
  have hp : (1:ℝ) ≤ q.P := by exact_mod_cast q.hp
  have ht : (q.P:ℝ) ≤ w.model.p := by
    change (q.P:ℝ) ≤ (w.a:ℝ)+w.b
    exact_mod_cast hw.2.2.1
  have h0 := zero_lt_one.trans_le hp
  unfold Family.effective endpoint
  exact (div_le_div_of_nonneg_right hw.2.2.2.2 (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (q.hl.trans q.hlu) (sq_pos_of_pos h0)
      (pow_le_pow_left₀ h0.le ht _))

theorem endpoint_range : 0 ≤ q.endpoint ∧ q.endpoint ≤ 1 := by
  have hh := (q.pick q.P le_rfl).effective_range
  rw [q.pick_value] at hh
  exact hh

theorem consecutive (w : Family) (hw : q.member w) (k : ℕ) (hk : 1 ≤ k)
    (he : k%2=0) :
    w.baseLimit k = lowerCol k w.effective ∧
    w.baseLimit (k+1) = upperCol k w.effective := by
  have h : (-1:ℝ)^k=1 := by rw [show k=2*(k/2) by omega,pow_mul]; norm_num
  rw [w.descending_limit hw.1 hw.2.1 k hk, w.descending_limit hw.1 hw.2.1 (k+1) (by omega),
    pow_succ (-1:ℝ),h]
  simp [lowerCol,upperCol,baseline,show (k:ℝ)+1+1=k+2 by ring]
  left
  ring

theorem best_le (w : Family) (hw : q.member w) (k : ℕ) (hk : 1 ≤ k)
    (he : k%2=0) : q.best k ≤ w.best false k := by
  have h := q.consecutive w hw k hk he
  change q.best k ≤ min (w.baseLimit k) (w.baseLimit (k+1))
  rw [h.1,h.2]
  exact min_le_min (base_le _ hk w.effective_range.1)
    (upper_anti _ w.effective_range.1 (q.effective_bound w hw))

theorem word_strict (w : Family) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hi : 0 < w.words n k) (hr : Window.Box.region w n k) :
    w.baseLimit k < w.gap false n k := by
  by_cases hp : w.a+w.b=1
  · exact w.weighted_three_column_bound hp false n k hn hk hi
  rcases hr with h|h|h
  · contradiction
  · subst k
    exact w.first_bound false n hn hi
  · exact w.long_column false (by have := w.hp; omega) n k hk h

theorem strict (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (w : Family) (hw : q.member w)
    (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hi : 0 < w.words n k) (hr : Window.Box.region w n k) :
    q.best K < w.gap false n k := by
  exact (q.best_le w hw K hK he).trans_lt
    (((w.best_isLeast false K hK).2 ⟨k,hk,rfl⟩).trans_lt
      (word_strict w n k hn (by omega) hi hr))

end Band
end Patterns.Weighted.Switch
