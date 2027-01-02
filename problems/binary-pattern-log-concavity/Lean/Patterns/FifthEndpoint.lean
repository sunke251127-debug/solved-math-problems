import Patterns.FifthCertificate
import Patterns.AxisClosed

/-!
# Exact finite-length threshold for the fifth column

Consider any descending split with a + b = 2. In this single column the
critical root is included, and the sharp bound on every tail of lengths
is approached strictly from above throughout the closed range. Beyond
the root every sufficiently long word length fails. The lower bound
in this file is specific to the indicated column and orientation.
-/

noncomputable section
namespace Patterns.Weighted.Fifth
open Axis Filter Topology Low Switch

variable {Z : ℝ} (w : Family Z) {z t : ℝ}

theorem target (hz : 0 ≤ z) :
    oddGap 5 (z/2^2) = 6/7 * (1 - 6*(z^5 / mass5 z ^ 2)) := by
  have he : pol (z/2^2) 5 = mass5 z / 32 := by
    norm_num [pol, mass5]
    ring
  have hm : 0 < mass5 z := by unfold mass5; positivity
  unfold oddGap loss scale
  rw [he]
  push_cast
  field_simp
  ring

private theorem compare {a b c m : ℝ} (hb : 0 < b) (hm : 0 < m)
    (h : m^2 * a * c < (m^2 + z^5) * b^2) :
    6/7 * (1 - 6*(z^5/m^2)) < 6 * (1 - (a/120)*(c/5040)/(b/720)^2) := by
  field_simp
  linarith only [h]

theorem strict (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hh : septic w.z ≤ 0) (n : ℕ) (hi : 0 < w.words n 5) :
    oddGap 5 (w.z/2^2) < w.gap false n 5 := by
  have hz := w.hz
  rcases lt_or_ge n 12 with hn|hn
  · have hn' : 1 ≤ n := by
      by_contra! h
      have h0 : n = 0 := by omega
      simp [Family.words,count,h0] at hi
    let c := Center.ofFamily w n 5 hn' (by decide)
    have h6 : w.words n 6 = 0 := by
      refine le_antisymm (le_of_not_gt fun hu => ?_) (c.row_nonneg 6 hz)
      have hc := (c.support_fixed hz (show 2 ≤ c.p from hp.ge) 6).mp hu
      change 2*6 + (if w.base then 1 else 0) ≤ n at hc
      rw [hb] at hc
      simp at hc
      omega
    simpa [Family.gap,h6] using odd_lt_factor 5 (show 0 ≤ w.z/2^2 by positivity)
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨ha,hb',hc⟩ := three_entries w hb hs hp x
    rw [hb'] at hi
    have hpos : 0 < center x w.z := by linarith only [hi]
    rw [target hz]
    norm_num only [Family.gap, show 5-1=4 by rfl, show 5+1=6 by rfl,
      ha, hb', hc, Bool.false_eq_true, if_false, Nat.cast_ofNat]
    exact compare hpos (by unfold mass5; positivity) (certificate (Nat.cast_nonneg _) hz hh)

theorem above (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hh : 0 < septic w.z) :
    ∀ᶠ n in atTop, 0 < w.words n 5 ∧ w.gap false n 5 < oddGap 5 (w.z/2^2) := by
  filter_upwards [word_tail w hb hs hp rfl (show 5%2=1 by decide)] with n hn
  exact ⟨hn.1, by simpa using hn.2.2 ((positive_iff w.hz).mp hh)⟩

/-- Keep only the fifth score of this particular family. -/
def tail (N : ℕ) : Set ℝ :=
  {g | ∃ n ≥ N, 0 < w.words n 5 ∧ g = w.gap false n 5}

/-- The positive root itself passes every finite test, even on a tail
chosen after the activity. No member of the tail attains the infimum. -/
theorem tail_iff (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (ht : 0 < t) (he : septic t = 0) (N : ℕ) :
    let g := oddGap 5 (w.z/2^2)
    (IsGLB (tail w N) g ∧ g ∉ tail w N) ↔ w.z ≤ t := by
  dsimp only
  rw [← range_iff ht he w.hz]
  constructor
  · rintro ⟨h,_⟩
    by_contra! hh
    obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop N).and (above w hb hs hp hh)).exists
    exact hg.not_ge (h.1 ⟨n,hn,hi,rfl⟩)
  intro hh
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨n,_,hi,rfl⟩
    exact (strict w hb hs hp hh n hi).le
  · intro b h
    by_contra! hlt
    have hlim := w.gap_tendsto false 5 (by decide)
    rw [limit_eq w hb hs hp rfl (by decide)] at hlim
    push_cast at hlim
    obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop N).and
      ((w.supported_eventually 5).and (hlim.eventually_lt_const hlt))).exists
    exact hg.not_ge (h ⟨n,hn,hi,rfl⟩)
  · rintro ⟨n,_,hi,hg⟩
    exact (strict w hb hs hp hh n hi).ne hg

end Patterns.Weighted.Fifth
