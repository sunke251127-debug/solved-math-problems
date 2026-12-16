import Patterns.SwitchRoots

/-! From the scalar comparison to the two literal column limits. -/

noncomputable section
namespace Patterns.Weighted.Family
open Switch

variable (w : Family)

def effective : ℝ := w.z/w.model.p^2

def baseLimit (k : ℕ) : ℝ := column w.model (w.correction false) k

theorem effective_range : 0 ≤ w.effective ∧ w.effective ≤ 1 := by
  have hp := w.model.hp
  have hd : (1:ℝ) ≤ w.model.p^2 := by nlinarith
  exact ⟨div_nonneg w.hz (sq_nonneg _),(div_le_one (by linarith)).mpr (w.hz'.trans hd)⟩

private theorem scale_mass (hb : w.base=true) (hs : w.start=true) (k : ℕ) :
    mass w.model k = w.model.p^k * pol w.effective k := by
  have ht : w.model.boundary=0 := by simp [model,hb,hs]
  have hp : 0 < w.model.p := lt_of_lt_of_le zero_lt_one w.model.hp
  have hz : w.model.z = w.z := rfl
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [mass,pol,ht]
    | j+2 =>
      rw [mass, pol, ih (j+1) (by omega), ih j (by omega),hz, pow_add w.model.p j 2,
        pow_succ w.model.p j]
      unfold effective
      field_simp

theorem descending_limit (hb : w.base=true) (hs : w.start=true)
    (k : ℕ) (hk : 1 ≤ k) :
    w.baseLimit k = ((k:ℝ)+1)/(k+2) *
      (1+((k:ℝ)+1)*(-1:ℝ)^k*loss k w.effective) := by
  have ht : w.model.boundary=0 := by simp [model,hb,hs]
  have hd : w.model.degreeShift=1 := by simp [model,hb,hs]
  have hr : w.model.rowShift=0 := by simp [model,hb,hs]
  have hdet : det w.model k = (-1:ℝ)^k*w.z^k := by
    rw [det,ht,hr,Nat.add_zero,zero_mul,zero_sub,← pow_succ,Nat.sub_add_cancel hk,
      ← mul_pow]
    simp [model]
  rw [baseLimit,column,scale,correction,if_neg (by decide),gamma,hdet,hd,hr,
    Nat.add_zero,w.scale_mass hb hs k, Nat.cast_one,add_assoc,one_add_one_eq_two]
  congr 2
  rw [loss,show w.effective^k=w.z^k/(w.model.p^k)^2 by
    rw [effective,div_pow,← pow_mul,mul_comm 2 k,pow_mul]]
  rw [mul_pow]
  ring

theorem descending_difference (hb : w.base=true) (hs : w.start=true)
    (k : ℕ) (hk : 1 ≤ k) :
    (w.baseLimit k-w.baseLimit (k+1))*(((k:ℝ)+2)*(k+3)) =
      (-1:ℝ)^k*compareAt k w.effective-1 := by
  rw [w.descending_limit hb hs k hk, w.descending_limit hb hs (k+1) (by omega),
    pow_succ (-1:ℝ) k, compareAt]
  push_cast
  rw [show (k:ℝ)+1+2=k+3 by ring]
  field_simp
  ring

theorem descending_even (hb : w.base=true) (hs : w.start=true)
    (k : ℕ) (hk : 1 ≤ k) (he : k%2=0) :
    (w.baseLimit k < w.baseLimit (k+1) ↔ compareAt k w.effective < 1) ∧
    (w.baseLimit k = w.baseLimit (k+1) ↔ compareAt k w.effective = 1) ∧
    (w.baseLimit (k+1) < w.baseLimit k ↔ 1 < compareAt k w.effective) := by
  have ht := w.descending_difference hb hs k hk
  have hv : (-1:ℝ)^k=1 := by
    obtain ⟨j,rfl⟩ : ∃ j, k=2*j := ⟨k/2,by omega⟩
    rw [pow_mul]; norm_num
  rw [hv,one_mul] at ht
  have hp : 0 < ((k:ℝ)+2)*(k+3) := by positivity
  have hx : (w.baseLimit k-w.baseLimit (k+1))*(((k:ℝ)+2)*(k+3)) < 0 ↔
      w.baseLimit k < w.baseLimit (k+1) := by
    simpa using (mul_lt_mul_iff_left₀ hp (b:=w.baseLimit k-w.baseLimit (k+1)) (c:=0))
  rw [ht,sub_neg] at hx
  have hz := mul_pos_iff_of_pos_right hp (a:=w.baseLimit k-w.baseLimit (k+1))
  rw [ht,sub_pos,sub_pos] at hz
  refine ⟨hx.symm,?_,hz.symm⟩
  have hm := congrArg (fun y => y=0) ht
  simpa [hp.ne',sub_eq_zero] using hm

theorem descending_odd (hb : w.base=true) (hs : w.start=true)
    (k : ℕ) (hk : 1 ≤ k) (ho : k%2=1) : w.baseLimit k < w.baseLimit (k+1) := by
  have ht := w.descending_difference hb hs k hk
  have hv : (-1:ℝ)^k= -1 := by
    obtain ⟨j,rfl⟩ : ∃ j, k=2*j+1 := ⟨k/2,by omega⟩
    rw [pow_succ,pow_mul]; norm_num
  rw [hv] at ht
  have hx := w.effective_range.1
  have hn : 0 ≤ compareAt k w.effective := by unfold compareAt loss; positivity
  have hp : 0 < ((k:ℝ)+2)*(k+3) := by positivity
  by_contra! h
  linarith only [ht,hn,mul_nonneg (sub_nonneg.mpr h) hp.le]

end Patterns.Weighted.Family
