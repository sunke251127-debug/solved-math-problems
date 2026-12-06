import Ascent.PeakCriterion
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace Ascent.NonP

open Filter Polynomial

/-- Choose the first coefficient of maximal degree. Multiplying any earlier coefficient
    by X still gives degree at most that of the chosen pivot. -/
private theorem pivot {d : ℕ} (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) :
    ∃ j, P j ≠ 0 ∧ ∀ i, (if i < j then X * P i else P i).degree ≤ (P j).degree := by
  classical
  obtain ⟨u, hu⟩ := nz
  obtain ⟨k, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => (P i).degree) ⟨u,Finset.mem_univ _⟩
  let S := Finset.univ.filter (fun i => (P i).degree = (P k).degree)
  have hS : S.Nonempty := ⟨k,by simp [S]⟩
  let j := S.min' hS
  have hj : (P j).degree = (P k).degree := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hpj : P j ≠ 0 := by
    intro hz
    have hh := hm u (Finset.mem_univ u)
    rw [← hj,hz,Polynomial.degree_zero] at hh
    exact hu (Polynomial.degree_eq_bot.mp (le_bot_iff.mp hh))
  refine ⟨j,hpj,?_⟩
  intro i
  have hle : (P i).degree ≤ (P j).degree := hj ▸ hm i (Finset.mem_univ i)
  split
  · rename_i hij
    have hlt : (P i).degree < (P j).degree := lt_of_le_of_ne hle fun he =>
      (not_le_of_gt hij) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hj⟩))
    by_cases hi : P i = 0
    · simp [hi]
    · have hn : (P i).natDegree < (P j).natDegree := by
        simpa [Polynomial.degree_eq_natDegree hi, Polynomial.degree_eq_natDegree hpj] using hlt
      have hx : (X : ℝ[X]) * P i ≠ 0 := mul_ne_zero X_ne_zero hi
      rw [Polynomial.degree_eq_natDegree hx, Polynomial.degree_eq_natDegree hpj,
        Polynomial.natDegree_X_mul hi]
      exact_mod_cast (show (P i).natDegree + 1 ≤ (P j).natDegree from hn)
  · exact hle

/-- A single uniform coefficient bound for a finite recurrence on a tail of ℕ. -/
private theorem pivot_bounds {d : ℕ} (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) (start : ℕ) :
    ∃ (j : Fin d) (K : ℝ) (N : ℕ), 0 < K ∧ start ≤ N ∧
      ∀ n ≥ N, 0 < |(P j).eval (n:ℝ)| ∧
        ∀ i, (if i < j then (n:ℝ) else 1) * |(P i).eval (n:ℝ)| ≤ K * |(P j).eval (n:ℝ)| := by
  classical
  obtain ⟨j,hj,hdeg⟩ := pivot P nz
  let Q (i : Fin d) : ℝ[X] := if i < j then X * P i else P i
  have polyBound (i : Fin d) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, |(Q i).eval (n:ℝ)| ≤ c * |(P j).eval (n:ℝ)| := by
    obtain ⟨c,hc,h⟩ := ((Q i).isBigO_atTop_of_degree_le (P j) (hdeg i)).exists_pos
    refine ⟨c,hc,?_⟩
    have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa [Real.norm_eq_abs] using ht.eventually h.bound
  choose c hc he using polyBound
  let K := 1 + ∑ i, c i
  have hK : 0 < K := by
    have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (hc i).le
    dsimp [K]
    linarith
  have hroot : ∀ᶠ n : ℕ in atTop, (P j).eval (n:ℝ) ≠ 0 :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((P j).eventually_atTop_not_isRoot hj)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i, |(Q i).eval (n:ℝ)| ≤ c i * |(P j).eval (n:ℝ)| :=
    Filter.eventually_all.mpr he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hall.and hroot)
  refine ⟨j,K,max start N,hK,le_max_left _ _,?_⟩
  intro n hn
  obtain ⟨hi,hnz⟩ := hN n ((le_max_right _ _).trans hn)
  refine ⟨abs_pos.mpr hnz,?_⟩
  intro i
  have hci := Finset.single_le_sum (s := Finset.univ)
    (fun a _ => (hc a).le) (Finset.mem_univ i)
  have hcK : c i ≤ K := by dsimp [K]; linarith
  have hh := (hi i).trans (mul_le_mul_of_nonneg_right hcK (abs_nonneg _))
  by_cases hij : i < j <;> simpa [Q,hij,abs_mul] using hh

theorem no_polynomial_recurrence_of_peaks {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (peaks : HasLargePeaks b) {d : ℕ} (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) (start : ℕ) :
    ¬ ∀ n ≥ start, ∑ i, (P i).eval (n:ℝ) * b (n+i) = 0 := by
  intro recurrence
  obtain ⟨j,K,N,hK,hs,dominant⟩ := pivot_bounds P nz start
  exact PeakCriterion.no_dominant_recurrence hb peaks (fun i n => (P i).eval (n:ℝ)) j
    hK dominant (fun n hn => recurrence n (hs.trans hn))

private noncomputable def rising : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => rising i * (X + C ((i:ℝ)+1))

private theorem rising_eval (i n : ℕ) :
    (rising i).eval (n:ℝ) * (n.factorial:ℝ) = ((n+i).factorial : ℝ) := by
  induction i with
  | zero => simp [rising]
  | succ i ih =>
    simp only [rising,eval_mul,eval_add,eval_X,eval_C]
    rw [show n+(i+1) = (n+i)+1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ← ih]
    push_cast
    ring

private theorem rising_ne_zero (i : ℕ) : rising i ≠ 0 := by
  intro h
  have hr := rising_eval i 0
  simp [h] at hr
  have hp : (0:ℝ) < i.factorial := by positivity
  linarith

/-- If the factorial-normalized coefficients have large weighted peaks, the original
    coefficients admit no nonzero, eventually valid recurrence over real polynomials. -/
theorem no_polynomial_recurrence {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (peaks : HasLargePeaks (fun n => a n / n.factorial)) {d : ℕ}
    (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) (start : ℕ) :
    ¬ ∀ n ≥ start, ∑ i, (P i).eval (n:ℝ) * a (n+i) = 0 := by
  intro recurrence
  let Q (i : Fin d) := P i * rising i.val
  obtain ⟨u,hu⟩ := nz
  apply no_polynomial_recurrence_of_peaks (b := fun n => a n / n.factorial)
    (fun n => div_nonneg (ha n) (by positivity)) peaks Q
    ⟨u,mul_ne_zero hu (rising_ne_zero u)⟩ start
  intro n hn
  apply (mul_eq_zero.mp ?_).resolve_right (show (n.factorial:ℝ) ≠ 0 by positivity)
  rw [Finset.sum_mul]
  calc
    _ = ∑ i : Fin d, (P i).eval (n:ℝ) * a (n+i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hnz : ((n+i.val).factorial:ℝ) ≠ 0 := by positivity
      dsimp only [Q]
      rw [eval_mul]
      calc
        _ = (P i).eval (n:ℝ) * (a (n+i) / (n+i.val).factorial) *
          ((rising i.val).eval (n:ℝ) * n.factorial) := by ring
        _ = _ := by rw [rising_eval]; field_simp
    _ = 0 := recurrence n hn

end Ascent.NonP
