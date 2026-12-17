import Patterns.CutoffLimit

/-! Eventual finite differences. A constant d-th forward difference
gives the leading term c n^d/d!. -/

open Filter Topology
noncomputable section

namespace Patterns.Nested

def diff (f : ℕ → ℝ) (n : ℕ) := f (n+1) - f n

def Lead : ℕ → (ℕ → ℝ) → ℝ → Prop
  | 0, f, c => ∀ᶠ n in atTop, f n = c
  | d+1, f, c => Lead d (diff f) c

namespace Lead
variable {d : ℕ} {f g : ℕ → ℝ} {c b : ℝ}

theorem congr (hf : Lead d f c) (h : ∀ᶠ n in atTop, f n = g n) : Lead d g c := by
  induction d generalizing f g with
  | zero =>
    rw [Lead] at hf ⊢
    filter_upwards [hf, h] with n hn hg
    exact hg.symm.trans hn
  | succ d ih =>
    rw [Lead] at hf ⊢
    apply ih hf
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [diff, diff, hN n hn, hN (n+1) (by omega)]

theorem zero (d : ℕ) : Lead d (fun _ => 0) 0 := by
  induction d with
  | zero => simp [Lead]
  | succ d ih =>
    rw [Lead]
    apply ih.congr
    filter_upwards with n
    simp [diff]

theorem add (hf : Lead d f c) (hg : Lead d g b) : Lead d (fun n => f n + g n) (c+b) := by
  induction d generalizing f g with
  | zero =>
    simp only [Lead] at hf hg ⊢
    filter_upwards [hf, hg] with n hn hm
    rw [hn, hm]
  | succ d ih =>
    rw [Lead] at hf hg ⊢
    apply (ih hf hg).congr
    filter_upwards with n
    simp only [diff]
    ring

theorem sub (hf : Lead d f c) (hg : Lead d g b) : Lead d (fun n => f n - g n) (c-b) := by
  induction d generalizing f g with
  | zero =>
    simp only [Lead] at hf hg ⊢
    filter_upwards [hf, hg] with n hn hm
    rw [hn, hm]
  | succ d ih =>
    rw [Lead] at hf hg ⊢
    apply (ih hf hg).congr
    filter_upwards with n
    simp only [diff]
    ring

theorem scale (hf : Lead d f c) (r : ℝ) : Lead d (fun n => r*f n) (r*c) := by
  induction d generalizing f with
  | zero =>
    simp only [Lead] at hf ⊢
    filter_upwards [hf] with n hn
    rw [hn]
  | succ d ih =>
    rw [Lead] at hf ⊢
    apply (ih hf).congr
    filter_upwards with n
    simp [diff, mul_sub]

theorem delay (hf : Lead d f c) (i : ℕ) : Lead d (fun n => f (n-i)) c := by
  induction d generalizing f with
  | zero =>
    rw [Lead] at hf ⊢
    obtain ⟨N,hN⟩ := eventually_atTop.1 hf
    filter_upwards [eventually_ge_atTop (N+i)] with n hn
    exact hN _ (by omega)
  | succ d ih =>
    rw [Lead] at hf ⊢
    apply (ih hf).congr
    filter_upwards [eventually_ge_atTop i] with n hn
    simp only [diff, show n-i+1 = n+1-i by omega]

theorem raise (hf : Lead d f c) : Lead (d+1) f 0 := by
  induction d generalizing f with
  | zero =>
    rw [Lead] at hf
    rw [Lead, Lead]
    obtain ⟨N,hN⟩ := eventually_atTop.1 hf
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [diff, hN _ (by omega), hN _ hn, sub_self]
  | succ d ih =>
    rw [Lead] at hf ⊢
    exact ih hf

theorem weaken {j : ℕ} (hf : Lead d f c) (h : d < j) : Lead j f 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ j by omega)
  induction r with
  | zero => exact hf.raise
  | succ r ih => exact (ih (by omega)).raise

theorem diff_delay (hf : Lead (d+1) f c) (i : ℕ) :
    Lead d (fun n => f n - f (n-i)) (i*c) := by
  rw [Lead] at hf
  induction i with
  | zero => simpa using zero d
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    apply (ih.add (hf.delay (i+1))).congr
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    rw [diff, show n-(i+1)+1 = n-i by omega]
    ring

private theorem lower_zero (hf : Lead (d+1) f 0) : ∃ b, Lead d f b := by
  induction d generalizing f with
  | zero =>
    rw [Lead, Lead] at hf
    obtain ⟨N,hN⟩ := eventually_atTop.1 hf
    refine ⟨f N, ?_⟩
    rw [Lead]
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h := hN n hn
      rw [diff, sub_eq_zero] at h
      exact h.trans ih
  | succ d ih =>
    rw [Lead] at hf
    obtain ⟨b, h⟩ := ih hf
    exact ⟨b, h⟩

private theorem binomial (d : ℕ) : Lead d (fun n => (n.choose d : ℝ)) 1 := by
  induction d with
  | zero => simp [Lead]
  | succ d ih =>
    rw [Lead]
    apply ih.congr
    filter_upwards with n
    simp [diff, Nat.choose_succ_succ]

/-- A constant eventual forward difference of order d determines the
leading term, including the case of a zero coefficient. -/
theorem tendsto (hf : Lead d f c) :
    Tendsto (fun n => f n / (n : ℝ)^d) atTop (𝓝 (c / (d.factorial : ℝ))) := by
  induction d generalizing f c with
  | zero =>
    rw [Lead] at hf
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds.congr' (hf.mono fun _ h => h.symm)
  | succ d ih =>
    have hsub := hf.sub ((binomial (d+1)).scale c)
    rw [mul_one, sub_self] at hsub
    obtain ⟨b, hb⟩ := lower_zero hsub
    have h₀ := (ih hb).mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have h₁ := (shifted_choose_leading 0 (d+1)).const_mul c
    have hs := h₀.add h₁
    rw [mul_zero, zero_add, ← mul_div_assoc, mul_one] at hs
    apply hs.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Nat.sub_zero, pow_succ]
    field_simp
    ring

end Lead
end Patterns.Nested
