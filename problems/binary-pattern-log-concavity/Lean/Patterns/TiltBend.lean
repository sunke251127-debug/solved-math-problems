import Patterns.TiltRow

/-! Symmetric perturbations at a strict interior bend. A multiplier
times a positive affine function retains log-concavity. A change of
slope is therefore affordable wherever the original inequality is strict. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length Filter Topology

abbrev Form := Coeffs →L[ℝ] ℝ

variable {a : Coeffs} {m j : ℕ} {u v w : ℝ}

/-- Equality in every adjacent test internal to the positive support. -/
def Flat (a : Coeffs) : Prop :=
  ∀ i, 0 < a i → 0 < a (i+2) → a i * a (i+2) = a (i+1)^2

private def tent (j : ℕ) (u v w : ℝ) (i : ℕ) : ℝ :=
  u + v * (↑(j-i) : ℝ) + w * (↑(i-j) : ℝ)

private theorem affine {i : ℕ} (hne : i+1 ≠ j) :
    tent j u v w i + tent j u v w (i+2) = 2 * tent j u v w (i+1) := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [tent,Nat.sub_eq_zero_of_le (by omega : i ≤ j),
      Nat.sub_eq_zero_of_le (by omega : i+1 ≤ j),Nat.sub_eq_zero_of_le (by omega : i+2 ≤ j),
      Nat.cast_sub (by omega : i+2 ≤ j),Nat.cast_sub (by omega : i+1 ≤ j),
      Nat.cast_sub (by omega : i ≤ j)]
    push_cast
    ring
  · simp only [tent,Nat.sub_eq_zero_of_le (by omega : j ≤ i),
      Nat.sub_eq_zero_of_le (by omega : j ≤ i+1),Nat.sub_eq_zero_of_le (by omega : j ≤ i+2),
      Nat.cast_sub (by omega : j ≤ i+2),Nat.cast_sub (by omega : j ≤ i+1),
      Nat.cast_sub (by omega : j ≤ i)]
    push_cast
    ring

private theorem bend_ok (ha : Row m a)
    (h : ∀ i, i+1 = j → a i * a (i+2) < a (i+1)^2) (u v w : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, Row m (a + t • (a * tent j u v w)) := by
  let q := tent j u v w
  let p (i : ℕ) (t : ℝ) := 1 + t*q i
  have hc (i : ℕ) : Continuous (p i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ range (m+1), 0 < p i t := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact continuousAt_const.eventually_lt (hc i).continuousAt (by simp [p])
  have hk : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ range (m+1), i+1=j →
      a i * p i t * (a (i+2) * p (i+2) t) < (a (i+1) * p (i+1) t)^2 := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases he : i+1=j
    · have hf (l : ℕ) : Continuous (fun t => a l * p l t) := continuous_const.mul (hc l)
      filter_upwards [((hf i).mul (hf (i+2))).continuousAt.eventually_lt
        ((hf (i+1)).pow 2).continuousAt (x₀ := 0) (by simpa [p] using h i he)]
        with t ht _ using ht
    · exact Eventually.of_forall fun _ e => (he e).elim
  filter_upwards [hp,hk] with t ht hk
  have he : a + t • (a * tent j u v w) = fun i => a i * p i t := by
    funext i
    simp only [p,q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [he]
  have hpos (i : ℕ) : 0 < a i * p i t ↔ 0 < a i := by
    by_cases hi : i ≤ m
    · exact mul_pos_iff_of_pos_right (ht i (mem_range.mpr (by omega)))
    · simp [ha.off i (by omega)]
  refine of_adj (fun i => ?_) (fun i hi => by rw [ha.off i hi,zero_mul]) ?_ ?_
  · rcases (ha.nn i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul]
    · exact ((hpos i).mpr hi).le
  · intro i l k hil hlk hi hk
    exact (hpos _).mpr (ha.interval hil hlk ((hpos _).mp hi) ((hpos _).mp hk))
  · intro i
    by_cases hi : i+2 ≤ m
    · by_cases hj : i+1=j
      · exact (hk i (mem_range.mpr (by omega)) hj).le
      · have e : p i t + p (i+2) t = 2 * p (i+1) t := by
          unfold p q
          linarith only [congrArg (fun x : ℝ => t*x) (affine (u := u) (v := v) (w := w) hj)]
        have h₁ : p i t * p (i+2) t ≤ p (i+1) t ^ 2 := by
          nlinarith only [sq_nonneg (p i t - p (i+2) t),
            congrArg (fun x : ℝ => x^2) e]
        have h₂ := mul_le_mul (ha.adj i) h₁
          (mul_nonneg (ht i (mem_range.mpr (by omega))).le
            (ht (i+2) (mem_range.mpr (by omega))).le) (sq_nonneg _)
        linarith only [h₂]
    · rw [ha.off _ (by omega : m < i+2),zero_mul,mul_zero]
      exact sq_nonneg _

private theorem linear_null (a b c d e f : ℝ) (ha : 0 < a) :
    ∃ u v w : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      u*a+v*b+w*c = 0 ∧ u*d+v*e+w*f = 0 := by
  by_cases h : a*e=b*d
  · exact ⟨-b,a,0,Or.inr (Or.inl ha.ne'),by ring,by linarith only [h]⟩
  · exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inr (sub_ne_zero.mpr h)),by ring,by ring⟩

private theorem eval_tent (L : Form) :
    L (a * tent j u v w) =
      u*L a + v*L (fun i => a i * ↑(j-i)) + w*L (fun i => a i * ↑(i-j)) := by
  have he : a * tent j u v w = u • a + v • (fun i => a i * ↑(j-i)) +
      w • (fun i => a i * ↑(i-j)) := by
    funext i
    simp only [tent,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul]

private theorem tent_ne (ha : Row m a) {i : ℕ} (hl : 0 < a i) (hu : 0 < a (i+2))
    (h : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : ∃ l ≤ m, (a * tent (i+1) u v w) l ≠ 0 := by
  by_contra! hz
  have e {l : ℕ} (hp : 0 < a l) : tent (i+1) u v w l = 0 :=
    (mul_eq_zero.mp (hz l (ha.inside hp))).resolve_left hp.ne'
  have h₀ := e hl
  have h₁ := e (ha.interval (by omega : i ≤ i+1) (by omega) hl hu)
  have h₂ := e hu
  simp [tent,show i-(i+1)=0 by omega,show i+1-(i+2)=0 by omega,
    show i+2-(i+1)=1 by omega] at h₀ h₁ h₂
  rcases h with h|h|h <;> apply h <;> linarith

/-- A strict bend supplies a nonzero two-sided variation annihilating two
prescribed forms. The first form is positive on the original row. -/
theorem variation (ha : Row m a) (h : ¬ Flat a) (L D : Form) (hL : 0 < L a) :
    ∃ z : Coeffs, (∃ i ≤ m, z i ≠ 0) ∧ L z = 0 ∧ D z = 0 ∧ Row m (a+z) ∧ Row m (a-z) := by
  unfold Flat at h
  push Not at h
  obtain ⟨i,hl,hu,hn⟩ := h
  let l := fun j => a j * ↑(i+1-j)
  let r := fun j => a j * ↑(j-(i+1))
  obtain ⟨u,v,w,hne,he,hf⟩ := linear_null (L a) (L l) (L r) (D a) (D l) (D r) hL
  let y := a * tent (i+1) u v w
  have h₁ : L y = 0 := (eval_tent L).trans he
  have h₂ : D y = 0 := (eval_tent D).trans hf
  have hb : ∀ᶠ t : ℝ in 𝓝 0, Row m (a+t • y) :=
    bend_ok (j := i+1) ha (by
      intro p hp
      rw [show p=i by omega]
      exact lt_of_le_of_ne (ha.adj i) hn) u v w
  have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ))
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Row m (a+t • y) ∧ Row m (a+(-t) • y) :=
    eventually_mem_nhdsWithin.and ((hb.and (hc.eventually hb)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hp,hq⟩ := hh.exists
  obtain ⟨x,hx,hy⟩ := tent_ne ha hl hu hne
  refine ⟨t • y,⟨x,hx, mul_ne_zero ht.ne' hy⟩,?_,?_,hp,?_⟩
  · rw [map_smul,h₁,smul_zero]
  · rw [map_smul,h₂,smul_zero]
  · rwa [sub_eq_add_neg,← neg_smul]

end Patterns.Relative
