import Patterns.TurningPhase

/-!
# A sharp strip for rounding both integer thresholds

For any selection between two successive cuts, subtract c/(z-t).
All sufficiently small positive increments have residual in an
arbitrarily small enlargement of [q,q+1]. Every interior residual
is attained arbitrarily close to t.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Filter Topology Set

def offsetAt (t c : ℝ) (n : ℕ) (z : ℝ) := (n:ℝ) - c/(z-t)

def Sharp (t c q : ℝ) (f : ℝ → ℕ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[>] t,
    offsetAt t c (f z) z ∈ Ioo (q-ε) (q+1+ε)) ∧
  ∀ x ∈ Ioo q (q+1), ∃ᶠ z in 𝓝[>] t, offsetAt t c (f z) z = x

variable {t c q d z y : ℝ} {N n : ℕ} {r : ℕ → ℝ} {f : ℝ → ℕ}

theorem offset_strict (hc : 0 < c) (n : ℕ) :
    StrictMonoOn (offsetAt t c n) (Ioi t) := by
  intro u hu v _ h
  exact sub_lt_sub_left (div_lt_div_of_pos_left hc (sub_pos.mpr hu) (sub_lt_sub_right h _)) _

theorem offset_step (t c z : ℝ) (n : ℕ) :
    offsetAt t c (n+1) z = offsetAt t c n z + 1 := by
  unfold offsetAt
  push_cast
  ring

theorem Bracket.inside (h : Bracket N r z n) (hr : Cuts t d N r c)
    (hy : N ≤ n-1) (hn : 0 < n) (hc : 0 < c) (ht : t < z) :
    offsetAt t c (n-1) (r (n-1)) + 1 ≥ offsetAt t c n z ∧
    offsetAt t c n (r n) ≤ offsetAt t c n z := by
  have hm := (offset_strict (t:=t) hc n).monotoneOn
  have hu := hm ht (hr.inside (n-1) hy).1 (h.upper _ hy (by omega))
  have hl := hm (hr.inside n h.large).1 ht h.lower
  rw [← offset_step,Nat.sub_add_cancel hn]
  exact ⟨hu,hl⟩

theorem Phase.strip (h : Phase t c r q) (hr : Cuts t d N r c)
    (hc : 0 < c) (hf : ∀ᶠ z in 𝓝[>] t, Bracket N r z (f z)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] t, offsetAt t c (f z) z ∈ Ioo (q-ε) (q+1+ε) := by
  have hg := hr.grows hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h.inverse.eventually_const_lt (sub_lt_self q hε)).and
    (h.inverse.eventually_lt_const (lt_add_of_pos_right q hε)))
  filter_upwards [hf,hg.eventually (eventually_gt_atTop (max N M)),self_mem_nhdsWithin]
    with z hz hn hzt
  obtain ⟨hu,hl⟩ := hz.inside hr (by omega) (by omega) hc hzt
  have hp : offsetAt t c (f z-1) (r (f z-1)) < q+ε := (hM (f z-1) (by omega)).2
  exact ⟨((hM (f z) (by omega)).1).trans_le hl,by linarith only [hu,hp]⟩

theorem Bracket.index (h : Bracket N r z n) (hr : Cuts t d N r c)
    {m : ℕ} (hm : N ≤ m) (hz : z ∈ Ioo (r (m+1)) (r m)) : n = m+1 := by
  refine le_antisymm (le_of_not_gt fun hl => hz.1.not_ge (h.upper _ (by omega) hl)) ?_
  by_contra! hx
  have h' : r m ≤ r n := by
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with rfl|hl
    · exact le_rfl
    exact (hr.anti _ h.large _ hl).le
  exact hz.2.not_ge (h'.trans h.lower)

end Patterns.Weighted.Turning
