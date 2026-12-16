import Patterns.ParityMaximum

/-! Stationarity at an interior maximum. Factoring by t-1 gives
the needed first variation using only finite algebra and continuity. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

private def LinearTerm (f : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ p : ℝ → ℝ, Continuous p ∧ p 1=v ∧ ∀ t, f t=f 1+(t-1)*p t

private theorem constant_term (c : ℝ) : LinearTerm (fun _ => c) 0 :=
  ⟨fun _ => 0,continuous_const,rfl,fun _ => by ring⟩

private theorem term_mul {f g : ℝ → ℝ} {u v : ℝ} (hf : LinearTerm f u) (hg : LinearTerm g v) :
    LinearTerm (fun t => f t*g t) (u*g 1+f 1*v) := by
  obtain ⟨p,hp,hp₁,ep⟩ := hf
  obtain ⟨q,hq,hq₁,eq⟩ := hg
  refine ⟨fun t => p t*g 1+f 1*q t+(t-1)*p t*q t,
    ((hp.mul continuous_const).add (continuous_const.mul hq)).add
      (((continuous_id.sub continuous_const).mul hp).mul hq),by simp [hp₁,hq₁],?_⟩
  intro t
  dsimp only
  rw [ep t,eq t]
  ring

private theorem term_add {f g : ℝ → ℝ} {u v : ℝ} (hf : LinearTerm f u) (hg : LinearTerm g v) :
    LinearTerm (fun t => f t+g t) (u+v) := by
  obtain ⟨p,hp,hp₁,ep⟩ := hf
  obtain ⟨q,hq,hq₁,eq⟩ := hg
  refine ⟨fun t => p t+q t,hp.add hq,by simp [hp₁,hq₁],?_⟩
  intro t
  dsimp only
  rw [ep t,eq t]
  ring

private theorem term_pow (n : ℕ) : LinearTerm (fun t => t^n) n := by
  induction n with
  | zero => simpa using constant_term 1
  | succ n ih =>
    have he : LinearTerm id 1 := ⟨fun _ => 1,continuous_const,rfl,by intro t; simp⟩
    simpa only [id,Nat.cast_succ,one_pow,mul_one,pow_succ] using term_mul ih he

private theorem term_square (v : ℝ) (k : ℕ) :
    LinearTerm (fun t => (1+v*t^k)^2) (2*(1+v)*v*k) := by
  have hh := term_add (constant_term 1) (term_mul (constant_term v) (term_pow k))
  have he := term_mul hh hh
  simp only [one_pow,zero_add,mul_one] at he
  rw [show 2*(1+v)*v*k=v*(k:ℝ)*(1+v)+(1+v)*(v*k) by ring]
  simpa only [sq] using he

private theorem term_zero {f : ℝ → ℝ} {v : ℝ} (hf : LinearTerm f v)
    (hl : ∀ᶠ t in 𝓝 (1:ℝ), f t ≤ f 1) : v=0 := by
  obtain ⟨p,hp,rfl,he⟩ := hf
  apply le_antisymm
  · apply le_of_tendsto (hp.continuousWithinAt (s := Set.Ioi 1) (x := 1)).tendsto
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t h ht
    exact nonpos_of_mul_nonpos_right (by linarith only [he t,h]) (sub_pos.mpr ht)
  · apply ge_of_tendsto (hp.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t h ht
    exact nonneg_of_mul_nonneg_right (by linarith only [he t,h]) (sub_pos.mpr ht)

def equation (d : ℕ) (q : ℝ) :=
  ((d:ℝ)+2)*(1-q^2)*(1-q^(d+2)) - 2*(1+q^2)*(1+q^(d+2))

private theorem vary (d : ℕ) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (hu : q*t ≤ 1)
    (hm : boost d q=penalty d) :
    t^d*(1+(-(q^2))*t^2)^2*(1+q^(d+2))^2
      ≤ (1-q^2)^2*(1+q^(d+2)*t^(d+2))^2 := by
  have hh := (boost_le d (mul_pos hq ht).le hu).trans_eq hm.symm
  simp only [boost,extra] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  simp only [mul_pow,pow_add] at hh ⊢
  apply le_of_mul_le_mul_left _ (pow_pos hq d)
  linarith only [hh]

private theorem stationary {d : ℕ} {q : ℝ} (hq : 0 < q) (hu : q < 1)
    (hm : boost d q=penalty d) : equation d q=0 := by
  have h₁ := term_mul (term_mul (term_pow d) (term_square (-(q^2)) 2))
    (constant_term ((1+q^(d+2))^2))
  have h₂ := term_mul (constant_term (-((1-q^2)^2))) (term_square (q^(d+2)) (d+2))
  have hv := term_add h₁ h₂
  have hh := term_zero hv (by
    have hc : Continuous (fun t : ℝ => q*t) := continuous_const.mul continuous_id
    have h : ∀ᶠ t : ℝ in 𝓝 1, q*t < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hu)
    filter_upwards [h,Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t h ht
    simp only [one_pow,mul_one,one_mul]
    linarith only [vary d hq ht h.le hm])
  simp only [one_pow,mul_one,one_mul,zero_mul,mul_zero,Nat.cast_add,Nat.cast_ofNat] at hh
  have hz : 0 < (1-q^2)*(1+q^(d+2)) :=
    mul_pos (by nlinarith) (by positivity)
  apply mul_left_cancel₀ hz.ne'
  change _ * equation d q = _
  unfold equation
  linarith only [hh]

theorem equation_strict (d : ℕ) : StrictAntiOn (equation d) (Set.Icc 0 1) := by
  intro x hx y hy h
  have h₀ := hx.1
  have h₁ := hy.2
  have hy₀ := hy.1
  have ha : x^2 < y^2 := pow_lt_pow_left₀ h h₀ (by decide)
  have hb : x^(d+2) ≤ y^(d+2) := pow_le_pow_left₀ h₀ h.le _
  have hc : 0 ≤ 1-y^2 := sub_nonneg.mpr (pow_le_one₀ hy₀ h₁)
  have he : 0 ≤ 1-y^(d+2) := sub_nonneg.mpr (pow_le_one₀ hy₀ h₁)
  unfold equation
  have ha₁ : ((d:ℝ)+2)*(1-y^2)*(1-y^(d+2)) ≤ ((d:ℝ)+2)*(1-x^2)*(1-x^(d+2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith) he
      (mul_nonneg (by positivity) (by linarith))
  have ha₂ : 2*(1+x^2)*(1+x^(d+2)) < 2*(1+y^2)*(1+y^(d+2)) :=
    calc
      _ < 2*(1+y^2)*(1+x^(d+2)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith only [ha₁,ha₂]

theorem equation_of_max {d : ℕ} {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1)
    (hm : boost d q=penalty d) : equation d q=0 := by
  rcases hl.eq_or_lt with h|h
  · subst q
    by_cases hd : d=0
    · norm_num [hd,equation]
    · have hp := penalty_pos d
      rw [← hm] at hp
      simp [boost,extra,zero_pow hd] at hp
  rcases hu.eq_or_lt with e|e
  · subst q
    have hp := penalty_pos d
    rw [← hm] at hp
    simp [boost,extra] at hp
  exact stationary h e hm

theorem equation_peak (d : ℕ) : equation d (peak d)=0 :=
  equation_of_max (peak_nn d) (peak_lt d).le rfl

theorem peak_iff {d : ℕ} {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    equation d q=0 ↔ q=peak d := by
  refine ⟨fun h => ?_,by rintro rfl; exact equation_peak _⟩
  exact (equation_strict d).injOn ⟨hl,hu⟩ ⟨peak_nn d,(peak_lt d).le⟩
    (h.trans (equation_peak d).symm)

theorem peak_zero : peak 0=0 :=
  ((peak_iff le_rfl zero_le_one).mp (by norm_num [equation])).symm

theorem penalty_zero : penalty 0=1 := by norm_num [penalty,peak_zero,boost,extra]

theorem max_iff {d : ℕ} {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    boost d q=penalty d ↔ q=peak d :=
  ⟨fun h => (peak_iff hl hu).mp (equation_of_max hl hu h),by rintro rfl; rfl⟩

end Patterns.Parity
