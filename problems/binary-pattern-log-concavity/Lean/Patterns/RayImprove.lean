import Patterns.RayPass

/-!
# A fixed shorter word wins at large weights when P is smaller than j

A negative first quotient produces one finite observation strictly below
the value at inverse length zero. Continuity in both variables makes it
strictly better than every sufficiently long word in that column.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern Filter Topology

variable {P K : ℕ} {c : Center}

theorem first_negative (h : Main P K c) (hj : P < firstOddAtLeast K) :
    (compactGap c).step.val 0 0 < 0 := by
  have ho : c.k%2 = 1 := by rw [h.2.2.2,firstOddAtLeast_odd]
  have hk : c.p < c.k := by rw [h.2.2.2,h.2.2.1]; exact hj
  rw [first_origin c h.1 h.2.1 ho]
  exact mul_neg_of_pos_of_neg (rate_pos c.hp _) (sub_neg.mpr (by exact_mod_cast hk))

private theorem fixed_entry (c : Center) :
    Tendsto (fun n : ℕ => entryAt c 0 (1/n) c.k) atTop (𝓝 (entryAt c 0 0 c.k)) := by
  have he := (entry_joint c c.k).comp (constant_weight 0)
  simp only [Function.comp_def] at he
  exact he

set_option maxHeartbeats 600000 in
theorem fixed_length (hn : (compactGap c).step.val 0 0 < 0) :
    ∃ m : ℕ, lengthBound c ≤ m ∧ 0 < entryAt c 0 (1/m) c.k ∧
      (compactGap c).val 0 (1/m) < (compactGap c).val 0 0 := by
  have ht := step_limit _ (regular_zero c)
  have hs := fixed_entry c
  obtain ⟨m,hm,hh,hi⟩ := ((eventually_ge_atTop (lengthBound c)).and
    ((hs.eventually_const_lt (entry_positive c c.k)).and (ht.eventually_lt_const hn))).exists
  exact ⟨m,hm,hh,sub_neg.mp (neg_of_mul_neg_right hi (by positivity))⟩

private theorem fixed_val (f : Fraction) (u : ℝ) (h : atPair 0 u f.bot ≠ 0) :
    Tendsto (fun x : ℝ × ℕ => f.val x.1 u) (around 0) (𝓝 (f.val 0 u)) := by
  have ht : Tendsto (fun x : ℝ × ℕ => (x.1,u)) (around 0) (𝓝 (0,u)) :=
    tendsto_fst.prodMk_nhds tendsto_const_nhds
  have he := (f.continuousAt h).tendsto.comp ht
  simp only [Function.comp_def] at he
  exact he

private theorem fixed_form (p : Form) (u : ℝ) :
    Tendsto (fun x : ℝ × ℕ => atPair x.1 u p) (around 0) (𝓝 (atPair 0 u p)) := by
  have ht : Tendsto (fun x : ℝ × ℕ => (x.1,u)) (around 0) (𝓝 (0,u)) :=
    tendsto_fst.prodMk_nhds tendsto_const_nhds
  have he := ((continuous_pair p).tendsto _).comp ht
  simp only [Function.comp_def] at he
  exact he

set_option maxHeartbeats 600000 in
theorem improve (hn : (compactGap c).step.val 0 0 < 0) (P K : ℕ) :
    ∃ N, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Shortens P K c N (1/t) := by
  obtain ⟨m,hm,hh,hi⟩ := fixed_length hn
  have hm' : 1 ≤ m := by unfold lengthBound at hm; omega
  have h₂ : Tendsto (fun x : ℝ × ℕ => entryAt c x.1 (1/m) c.k)
      (around 0) (𝓝 (entryAt c 0 (1/m) c.k)) :=
    fixed_form (entryForm c c.k) _
  have h₃ := fixed_val (compactGap c) _ (regular c hh.ne')
  have he : ∀ᶠ x in around 0, 0 < x.1 →
      0 < counts c (1/x.1) m c.k ∧ trial c (1/x.1) m < trial c (1/x.1) x.2 := by
    filter_upwards [Ray.supported c,h₂.eventually_const_lt hh,
      h₃.eventually_lt ((compactGap c).joint (regular_zero c)) hi] with x hs hx hl ht
    have hw := trial_at c ht hm hx
    rw [hw.2,(hs ht).2] at hl
    exact ⟨hw.1,lt_of_mul_lt_mul_left hl ht.le⟩
  obtain ⟨N,hN⟩ := Joint.rectangle
    (p:=fun t n => 0 < t → 0 < counts c (1/t) m c.k ∧
      trial c (1/t) m < trial c (1/t) n) he
  refine ⟨max N m,?_⟩
  filter_upwards [hN] with t he' ht n hn _ _
  have h := he' n ((le_max_left N m).trans hn.le) ht
  exact ⟨m,hm',le_max_right _ _,h.1,Or.inl h.2⟩

end Patterns.Weighted.Ray
