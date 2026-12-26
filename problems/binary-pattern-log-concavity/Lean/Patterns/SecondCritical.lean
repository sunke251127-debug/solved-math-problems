import Patterns.SecondGap
import Patterns.AxisFailure
import Patterns.AxisClosed

/-!
# Which side of the reference do critical columns approach?

At the first retained odd score the first-order zero activates
the odd reference. A negative second correction excludes the
root itself and forces a strict gap between that root and the
largest weight in the full validity set.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Filter Topology Set Axis Family Eventual Low Asymptotics

variable {Z : ℝ} (w : Family Z) {P j K : ℕ} {t : ℝ}

theorem critical_limit (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (ho : j%2 = 1) (he : firstCoeff P j w.z = 0) :
    let g := oddGap j (w.z/(P:ℝ)^2)
    Tendsto (fun n : ℕ => (n:ℝ)^2*(w.gap false n j-g)) atTop
      (𝓝 (((j:ℝ)+1-g)*correction w j)) := by
  have h := zero_bend w j (by omega) ((bend_eq w hb hs hp rfl ho).trans he)
  rwa [limit_eq w hb hs hp rfl ho] at h

theorem critical_error (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (ho : j%2 = 1) (he : firstCoeff P j w.z = 0) :
    let g := oddGap j (w.z/(P:ℝ)^2)
    (fun n : ℕ => w.gap false n j - g - ((j:ℝ)+1-g)*correction w j/n^2)
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)^3) := by
  have h := gap_error w j (by omega)
  simpa only [coefficient,limit_eq w hb hs hp rfl ho,bend_eq w hb hs hp rfl ho,he,
    mul_zero,zero_div,sub_zero,sq,zero_mul] using h

theorem critical_side (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (he : firstCoeff P (firstOddAtLeast K) w.z = 0) :
    let j := firstOddAtLeast K
    let D := reference P K w.z
    ∀ᶠ n in atTop, 0 < w.words n j ∧
      (0 < correction w j → D < w.gap false n j) ∧
      (correction w j < 0 → w.gap false n j < D) := by
  let j := firstOddAtLeast K
  have hp' : 1 ≤ P := hp ▸ w.hp
  have hf : 0 < (j:ℝ)+1-reference P K w.z := by
    rw [reference_odd hp' w.hz he.le]
    exact sub_pos.mpr (odd_lt_factor j (show 0 ≤ w.z/(P:ℝ)^2 by have := w.hz; positivity))
  have h := critical_limit w hb hs hp (firstOddAtLeast_odd K) he
  dsimp only at h ⊢
  rw [← reference_odd hp' w.hz he.le] at h
  rcases lt_trichotomy (correction w j) 0 with hn|hz|hn
  · filter_upwards [w.supported_eventually j, h.eventually_lt_const
      (mul_neg_of_pos_of_neg hf hn)] with n hi hlt
    exact ⟨hi,fun e => (e.asymm hn).elim,fun _ =>
      sub_neg.mp (neg_of_mul_neg_right hlt (sq_nonneg _))⟩
  · filter_upwards [w.supported_eventually j] with n hi
    exact ⟨hi,fun e => (e.ne' hz).elim,fun e => (e.ne hz).elim⟩
  · filter_upwards [w.supported_eventually j, h.eventually_const_lt
      (mul_pos hf hn)] with n hi hlt
    exact ⟨hi,fun _ => sub_pos.mp (pos_of_mul_pos_right hlt (sq_nonneg _)),
      fun e => (e.asymm hn).elim⟩

theorem excludes (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (hk : 1 ≤ K) (he : firstCoeff P (firstOddAtLeast K) w.z = 0)
    (hn : correction w (firstOddAtLeast K) < 0) : w.z ∉ valid P K := by
  have hp' : 1 ≤ P := hp ▸ w.hp
  obtain ⟨n,hn',hi,_,hg⟩ := ((eventually_ge_atTop 1).and
    (critical_side w hb hs hp he)).exists
  let c := Center.ofFamily w n (firstOddAtLeast K) hn' (firstOddAtLeast_pos K hk)
  intro hv
  exact (hg hn).not_ge ((valid_iff hp' hk w.hz).mp hv c ⟨hp.ge,le_firstOddAtLeast K⟩ hi)

theorem maximum (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) :
    ∃ b ∈ Icc 1 t, IsGreatest (valid P K) b := by
  have hs := valid_subset_cap hp hk
  rw [cap_eq hp hk ht he] at hs
  have hc := isCompact_Icc.of_isClosed_subset (valid_closed hp hk) hs
  have hu : (1:ℝ) ∈ valid P K := unit_valid hp hk ⟨zero_le_one,le_rfl⟩
  obtain ⟨b,hb⟩ := hc.exists_isGreatest ⟨1,hu⟩
  exact ⟨b,⟨hb.2 hu,(hs hb.1).2⟩,hb⟩

theorem maximum_lt (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (hk : 1 ≤ K) (ht : 0 < w.z) (he : firstCoeff P (firstOddAtLeast K) w.z = 0)
    (hn : correction w (firstOddAtLeast K) < 0) :
    ∃ b ∈ Ico 1 w.z, IsGreatest (valid P K) b := by
  obtain ⟨b,⟨hl,hr⟩,hg⟩ := maximum (P:=P) (hp ▸ w.hp) hk ht he
  have hx := excludes w hb hs hp hk he hn
  exact ⟨b,⟨hl,hr.lt_of_ne fun h => hx (h ▸ hg.1)⟩,hg⟩

end Patterns.Weighted.Second
