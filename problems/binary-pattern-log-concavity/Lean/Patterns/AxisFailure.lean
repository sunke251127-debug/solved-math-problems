import Patterns.AxisWords
import Patterns.AxisActive

/-!
# An unconditional upper endpoint for validity

A negative first correction at the first retained odd score excludes the
activity from the full set. In fact every shortest descending split fails
at all sufficiently large lengths. The sign alone gives no decision at
the root itself.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Filter Topology Set Family Low Switch

variable {P K j : ℕ} {z W : ℝ}

theorem odd_lt_factor (j : ℕ) (ht : 0 ≤ z) : oddGap j z < (j:ℝ)+1 := by
  have hl : 0 ≤ loss j z := div_nonneg (pow_nonneg ht _) (sq_nonneg _)
  have h : oddGap j z ≤ scale 1 j :=
    mul_le_of_le_one_right (by unfold scale; positivity)
      (sub_le_self _ (mul_nonneg (by positivity) hl))
  have h₁ : scale 1 j < 1 := by
    unfold scale
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact (h.trans_lt h₁).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem reference_odd (hp : 1 ≤ P) (hz : 0 ≤ z)
    (hc : firstCoeff P (firstOddAtLeast K) z ≤ 0) :
    reference P K z = oddGap (firstOddAtLeast K) (z/(P:ℝ)^2) :=
  min_eq_right (odd_active hp hz (odd_le_succ K) (firstOddAtLeast_odd K) hc).le

theorem word_tail {Z : ℝ} (w : Family Z) (hb : w.base = true) (hs : w.start = true)
    (hl : w.a+w.b = P) (hw : w.z = z) (ho : j%2 = 1) :
    let g := oddGap j (z/(P:ℝ)^2)
    ∀ᶠ n in atTop, 0 < w.words n j ∧
      (0 < firstCoeff P j z → g < w.gap false n j) ∧
      (firstCoeff P j z < 0 → w.gap false n j < g) := by
  have h := first_limit w hb hs hl hw ho
  have hz : 0 ≤ z := hw ▸ w.hz
  have hpos := sub_pos.mpr (odd_lt_factor j
    (show 0 ≤ z/(P:ℝ)^2 by positivity))
  dsimp only at h ⊢
  rcases lt_trichotomy (firstCoeff P j z) 0 with hneg|he|hpos'
  · filter_upwards [w.supported_eventually j,
      h.eventually_lt_const (mul_neg_of_pos_of_neg hpos hneg)] with n hn hg
    exact ⟨hn, fun a => (a.asymm hneg).elim,
      fun _ => sub_neg.mp (neg_of_mul_neg_right hg (by positivity))⟩
  · filter_upwards [w.supported_eventually j] with n hn
    exact ⟨hn, fun a => (a.ne' he).elim, fun a => (a.ne he).elim⟩
  · filter_upwards [w.supported_eventually j,
      h.eventually_const_lt (mul_pos hpos hpos')] with n hn hg
    exact ⟨hn, fun _ => sub_pos.mp (pos_of_mul_pos_right hg (by positivity)),
      fun a => (a.asymm hpos').elim⟩

theorem negative_failure (hp : 1 ≤ P) (hz : 0 ≤ z)
    (hc : firstCoeff P (firstOddAtLeast K) z < 0) :
    ∀ (w : Family z), w.base = true → w.start = true → w.a+w.b = P → w.z = z →
      ∀ᶠ n in atTop, 0 < w.words n (firstOddAtLeast K) ∧
        w.gap false n (firstOddAtLeast K) < reference P K z := by
  intro w hb hs hl hw
  rw [reference_odd hp hz hc.le]
  filter_upwards [word_tail w hb hs hl hw (firstOddAtLeast_odd K)] with n hn
  exact ⟨hn.1, hn.2.2 hc⟩

theorem valid_nonneg (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K) :
    0 ≤ firstCoeff P (firstOddAtLeast K) z := by
  by_contra! hc
  let w := shortest P hp z hv.1
  let j := firstOddAtLeast K
  have h := negative_failure hp hv.1 hc w rfl rfl rfl rfl
  obtain ⟨n,hn,hi,hg⟩ := ((eventually_ge_atTop 1).and h).exists
  let c := Center.ofFamily w n j hn (firstOddAtLeast_pos _ hk)
  exact hg.not_ge ((valid_iff hp hk hv.1).mp hv c ⟨le_rfl,le_firstOddAtLeast K⟩ hi)

/-- The cap is the whole nonnegative axis if j ≤ P. Otherwise it is
the closed segment from zero to the unique root. -/
def cap (P K : ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ 0 ≤ firstCoeff P (firstOddAtLeast K) z}

theorem valid_subset_cap (hp : 1 ≤ P) (hk : 1 ≤ K) : valid P K ⊆ cap P K :=
  fun _ hv => ⟨hv.1, valid_nonneg hp hk hv⟩

theorem cap_unbounded (hp : 1 ≤ P) (hk : 1 ≤ K) (h : firstOddAtLeast K ≤ P) :
    cap P K = Ici 0 :=
  Subset.antisymm (fun _ hx => hx.1) fun _ hx =>
    ⟨hx,(coeff_pos_of_le hp (firstOddAtLeast_pos K hk) h hx).le⟩

theorem cap_eq (hp : 1 ≤ P) (hk : 1 ≤ K) (hw : 0 < W)
    (he : firstCoeff P (firstOddAtLeast K) W = 0) : cap P K = Icc 0 W := by
  ext z
  refine ⟨fun h => ⟨h.1,?_⟩, fun h => ⟨h.1,?_⟩⟩
  · exact not_lt.mp fun hl => h.2.not_gt
      ((coeff_sign hp (firstOddAtLeast_pos K hk) hw he h.1).2.mpr hl)
  · exact not_lt.mp fun hl => h.2.not_gt
      ((coeff_sign hp (firstOddAtLeast_pos K hk) hw he h.1).2.mp hl)

/-- The unique long-word endpoint bounds the full validity set. All
weights above it have a strict witness at every sufficiently large n. -/
theorem endpoint (hp : 1 ≤ P) (hk : 1 ≤ K) (h : P < firstOddAtLeast K) :
    ∃! W : ℝ, 0 < W ∧ firstCoeff P (firstOddAtLeast K) W = 0 ∧
      valid P K ⊆ Icc 0 W ∧
      ∀ z : ℝ, W < z → ∀ (w : Family z), w.base = true → w.start = true →
        w.a+w.b = P → w.z = z →
        ∀ᶠ n in atTop, 0 < w.words n (firstOddAtLeast K) ∧
          w.gap false n (firstOddAtLeast K) < reference P K z := by
  have hj := firstOddAtLeast_pos K hk
  obtain ⟨W, ⟨hw,he⟩, unique⟩ := (root_iff hp hj).mpr h
  refine ⟨W, ⟨hw,he,?_,?_⟩, fun v hv => unique v ⟨hv.1,hv.2.1⟩⟩
  · rw [← cap_eq hp hk hw he]
    exact valid_subset_cap hp hk
  · intro z hz
    have hz' := (hw.trans hz).le
    exact negative_failure hp hz' ((coeff_sign hp hj hw he hz').2.mpr hz)

end Patterns.Weighted.Axis
