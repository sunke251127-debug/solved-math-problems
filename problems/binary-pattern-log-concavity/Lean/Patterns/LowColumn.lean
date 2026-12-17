import Patterns.LowRoot
import Patterns.EnvelopeSharp

/-! At any activity the normalized odd-column root gives a necessary test
on literal counts. Crossing it forces a strict failure at every sufficiently
large word length in the shortest descending family. -/

noncomputable section
open Filter
namespace Patterns.Weighted.Low
open Switch Family

variable (P : ℕ) (hP : 1 ≤ P) (u : ℝ) (hu : 0 ≤ u)
include hP hu

theorem shortest_mass (j : ℕ) :
    mass (shortest P hP u hu).model j = (P : ℝ)^j * pol (u/(P : ℝ)^2) j := by
  let w := shortest P hP u hu
  have ht : w.model.boundary = 0 := rfl
  have hz : w.model.z = u := rfl
  have hp : w.model.p = P := by simp [w, shortest, Family.model]
  have hp' : 0 < (P : ℝ) := by exact_mod_cast hP
  change mass w.model j = _
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [mass,pol,ht,hp]
    | k+2 =>
      rw [mass, pol, ih (k+1) (by omega), ih k (by omega), hp, hz,
        pow_add (P:ℝ) k 2, pow_succ (P:ℝ) k]
      field_simp

theorem shortest_odd_limit (j : ℕ) (ho : j%2 = 1) :
    let v := shortest P hP u hu
    column v.model (v.correction false) j = oddGap j (u/(P:ℝ)^2) := by
  dsimp only
  rw [shortest_column P hP u hu j (by omega), shortest_mass, (Nat.odd_iff.mpr ho).neg_pow]
  rw [oddGap, loss, div_pow, ← pow_mul (P:ℝ), mul_comm 2 j, pow_mul, mul_pow]
  ring

theorem envelope_normalized (K j : ℕ) (hk : 1 ≤ K) (h : K ≤ j)
    (hn : j ≤ K+1) (ho : j%2 = 1) :
    envelope P hP u hu K = min (scale 1 K) (oddGap j (u/(P:ℝ)^2)) := by
  rw [envelope_eq P hP u hu K j hk h hn ho, shortest_mass]
  rw [oddGap, loss, div_pow, ← pow_mul (P:ℝ), mul_comm 2 j, pow_mul, mul_pow]
  congr 1
  ring

theorem oddGap_fails (j : ℕ) (ho : j%2 = 1) {η : ℝ} (h : oddGap j (u/(P:ℝ)^2) < η) :
    let v := shortest P hP u hu
    ∀ᶠ n in atTop, 0 < v.words n j ∧ v.gap false n j < η := by
  let v := shortest P hP u hu
  have hv : column v.model (v.correction false) j < η :=
    (shortest_odd_limit P hP u hu j ho).trans_lt h
  exact (v.supported_eventually j).and ((v.gap_tendsto false j (by omega)).eventually_lt_const hv)

theorem cutoff_necessary (K j : ℕ) (hj : K ≤ j) (ho : j%2 = 1)
    {η t : ℝ} (ht : 0 < t) (he : oddGap j t = η) (N : ℕ)
    (h : ∀ (v : Family u) (n k : ℕ), P ≤ v.a+v.b → v.z = u → 1 ≤ n → N ≤ n →
      K ≤ k → 0 < v.words n k → η ≤ v.gap false n k) :
    u ≤ (P:ℝ)^2*t := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (P:ℝ)^2),
    ← oddGap_le_iff (by omega : 1 ≤ j) ht he (by positivity)]
  by_contra! ha
  obtain ⟨n,hn,hi,hb⟩ := ((eventually_ge_atTop (max N 1)).and
    (oddGap_fails P hP u hu j ho ha)).exists
  exact hb.not_ge (h (shortest P hP u hu) n j le_rfl rfl (by omega) (by omega) hj hi)

/-- For column limits there is no restriction on the hit weight. -/
theorem column_test (K j : ℕ) (hk : 1 ≤ K) (hj : K ≤ j)
    (hn : j ≤ K+1) (ho : j%2 = 1) {η : ℝ} (he : η ≤ scale 1 K) :
    (∀ (v : Family u) (k : ℕ), P ≤ v.a+v.b → K ≤ k →
      η ≤ column v.model (v.correction false) k) ↔ η ≤ oddGap j (u/(P:ℝ)^2) := by
  constructor
  · intro h
    exact (h (shortest P hP u hu) j le_rfl hj).trans_eq (shortest_odd_limit P hP u hu j ho)
  · intro h v k hl hi
    apply le_trans _ (v.envelope_le_column P hP u hu hl v.hz' K k hk hi)
    rw [envelope_normalized P hP u hu K j hk hj hn ho]
    exact le_min he h

omit hu in
/-- A single critical activity for all four orientations and all column limits.
Beyond it the first retained odd score produces actual finite counterexamples. -/
theorem critical_weight (K j : ℕ) (hk : 1 ≤ K) (hj : K ≤ j)
    (hn : j ≤ K+1) (ho : j%2 = 1) {η : ℝ} (he : 0 ≤ η) (hs : η < scale 1 K) :
    ∃! t : ℝ, 0 < t ∧ oddGap j t = η ∧
      (∀ (z : ℝ) (_hz : 0 ≤ z),
        (∀ (v : Family z) (k : ℕ), P ≤ v.a+v.b → K ≤ k →
          η ≤ column v.model (v.correction false) k) ↔ z ≤ (P:ℝ)^2*t) ∧
      (∀ (z : ℝ) (hz : 0 ≤ z), (P:ℝ)^2*t < z →
        let w := shortest P hP z hz
        ∀ᶠ n in atTop, 0 < w.words n j ∧ w.gap false n j < η) := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  have hm : scale 1 K ≤ scale 1 j := by
    have h : (K : ℝ) ≤ j := by exact_mod_cast hj
    unfold scale
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨t,⟨ht,ht'⟩,uniq⟩ := oddGap_root ho he (hs.trans_le hm)
  have test (z : ℝ) (hz : 0 ≤ z) : η ≤ oddGap j (z/(P:ℝ)^2) ↔ z ≤ (P:ℝ)^2*t := by
    rw [oddGap_le_iff (hk.trans hj) ht ht' (by positivity),
      div_le_iff₀ (by positivity : 0 < (P:ℝ)^2),mul_comm t]
  refine ⟨t,⟨ht,ht',?_,?_⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  · intro z hz
    exact (column_test P hP z hz K j hk hj hn ho hs.le).trans (test z hz)
  · intro z hz h
    exact oddGap_fails P hP z hz j ho (lt_of_not_ge (fun h1 => h.not_ge ((test z hz).mp h1)))

end Patterns.Weighted.Low
