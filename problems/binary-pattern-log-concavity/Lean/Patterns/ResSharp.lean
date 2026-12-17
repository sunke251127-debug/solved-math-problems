import Patterns.ResWords

/-! Sharpness after any cutoff in score and length. The necessity theorem
applies at every extra length, and the equivalence here is for length three. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology

variable {Z : ℝ} (w : Family Z)

/-- Every positive activity other than the balanced one fails even when
the strict inequality is relaxed, and any finite rows and columns are dropped. -/
theorem balanced_of_tail (hz : 0 < w.z) (N K : ℕ)
    (ht : ∀ n k, 1 ≤ n → N ≤ n → K ≤ k → 0 < w.words n k → 1 ≤ w.gap true n k) :
    w.balanced := by
  by_contra h
  obtain ⟨n, hn, j, hj, hu, hlt⟩ := ((eventually_ge_atTop (max N 1)).and
    (w.adjacent_failure hz h (max K 1) (by omega))).exists
  exact hlt.not_ge (ht n j (by omega) (by omega) (by omega) hu)

theorem balanced_iff_tail (hp : w.a+w.b=1) (hz : 0 < w.z) (N K : ℕ) (hk : 1 ≤ K) :
    (∀ n k, 1 ≤ n → N ≤ n → K ≤ k → 0 < w.words n k → 1 < w.gap true n k) ↔
      (w.base ≠ w.start ∧ w.z=2) := by
  have he : w.balanced ↔ w.base ≠ w.start ∧ w.z=2 := by
    have ha : (w.a:ℝ)+w.b=1 := by exact_mod_cast hp
    unfold balanced
    rw [ha,one_add_one_eq_two]
  constructor
  · intro h
    exact he.mp (w.balanced_of_tail hz N K fun n k hn hl hc hu =>
      (h n k hn hl hc hu).le)
  · intro h n k hn _ hc hu
    exact w.balanced_gap (he.mpr h) hp true n k hn (hk.trans hc) hu

theorem balanced_approach (hb : w.balanced)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    Tendsto (fun n => w.gap useDegree n K) atTop (𝓝 1) := by
  have hd : w.model.degreeShift = 0 := by
    have hu := hb.1
    cases hx : w.base <;> cases hy : w.start <;> simp [hx, hy, model] at hu ⊢
  simpa only [gap, hd, Nat.cast_zero, add_zero, ite_self] using w.balanced_limit hb K hK

/-- The least retained score itself witnesses sharpness for both scalings. -/
theorem balanced_witness (hb : w.balanced)
    (useDegree : Bool) (N K : ℕ) (hK : 1 ≤ K) (x : ℝ) (hx : 1 < x) :
    ∃ n, 1 ≤ n ∧ N ≤ n ∧ 0 < w.words n K ∧ w.gap useDegree n K < x := by
  obtain ⟨n,hn,hu,hs⟩ := ((eventually_ge_atTop (max N 1)).and
    ((w.supported_eventually K).and ((w.balanced_approach hb useDegree K hK).eventually_lt_const hx))).exists
  exact ⟨n,by omega,by omega,hu,hs⟩

theorem balanced_sInf (hb : w.balanced) (hp : w.a+w.b=1)
    (useDegree : Bool) (N K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ N ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = 1 := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,hl,hu,_⟩ := w.balanced_witness hb useDegree N K hK 2 (by norm_num)
    exact ⟨_, n, K, hn, hl, le_rfl, hu, rfl⟩
  · rintro x ⟨n,k,hn,_,hk,hu,rfl⟩
    exact (w.balanced_gap hb hp useDegree n k hn (hK.trans hk) hu).le
  · intro x hx
    obtain ⟨n,hn,hl,hu,hs⟩ := w.balanced_witness hb useDegree N K hK x hx
    exact ⟨_, ⟨n,K,hn,hl,le_rfl,hu,rfl⟩, hs⟩

end Patterns.Weighted.Family
