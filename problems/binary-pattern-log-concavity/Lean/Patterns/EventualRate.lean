import Patterns.EventualExpansion
import Patterns.ResAlternation

/-! Pass the first-order expansion through the neighboring product.
This works for every family, weight and extra length. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Eventual

private def Near (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto f atTop (𝓝 1) ∧ Tendsto (fun n : ℕ => (n:ℝ)*(1-f n)) atTop (𝓝 a)

private theorem Near.mul {f g : ℕ → ℝ} {a b : ℝ} (hf : Near f a) (hg : Near g b) :
    Near (fun n => f n * g n) (a+b) := by
  have h := hf.2.add (hf.1.mul hg.2)
  rw [one_mul] at h
  refine ⟨by simpa only [one_mul] using hf.1.mul hg.1, h.congr' ?_⟩
  filter_upwards with n
  ring

private theorem Near.div {f g : ℕ → ℝ} {a b : ℝ} (hf : Near f a) (hg : Near g b) :
    Near (fun n => f n / g n) (a-b) := by
  have h := (hf.2.sub hg.2).div hg.1 one_ne_zero
  rw [div_one] at h
  refine ⟨by simpa only [div_one] using hf.1.div hg.1 one_ne_zero, h.congr' ?_⟩
  filter_upwards [hg.1.eventually_ne one_ne_zero] with n hn
  simp only [Pi.div_apply]
  field_simp
  ring

variable {Z : ℝ} (w : Family Z)

def meanCost (m : Model Z) (i : ℕ) := cost m i / mass m i

def wordDeficit (k : ℕ) : ℝ :=
  let s := k+w.model.degreeShift
  offsetSum s w.offset + s*meanCost w.model (k+w.model.rowShift)

def scaled (n k : ℕ) : ℝ :=
  unitScale (k+w.model.degreeShift) n * w.words n k / mass w.model (k+w.model.rowShift)

private theorem words_near (k : ℕ) : Near (fun n => scaled w n k) (wordDeficit w k) := by
  let s := k+w.model.degreeShift
  let r := k+w.model.rowShift
  have hp : w.model.p = ((w.a+w.b : ℕ) : ℝ) := by simp [Family.model]
  have hm := mass_pos w.model r
  have h₁ := (w.words_leading k).const_mul (s.factorial:ℝ)
  have he : (s.factorial:ℝ)*(mass w.model r / (s.factorial:ℝ)) = mass w.model r := by
    field_simp
  rw [he] at h₁
  have h₂ := (row_first w.model (w.a+w.b) hp s r w.offset).div_const (mass w.model r)
  have hd : (offsetSum s w.offset * mass w.model r + s * cost w.model r)/mass w.model r =
      wordDeficit w k := by
    change _ = offsetSum s w.offset + s * (cost w.model r / mass w.model r)
    field_simp
  rw [hd] at h₂
  constructor
  · have h := h₁.div_const (mass w.model r)
    rw [div_self hm.ne'] at h
    apply h.congr'
    filter_upwards with n
    unfold scaled unitScale
    dsimp [r,s]
    ring
  apply h₂.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold scaled
  rw [w.words_eq_entry _ _ hn]
  change _ = (n:ℝ)*(1-unitScale s n * row w.model (w.a+w.b) s n r w.offset / mass w.model r)
  field_simp

private theorem scale_ratio (s n : ℕ) (hn : 0 < n) :
    unitScale (s+1) n ^ 2 =
      ((s:ℝ)+1)/((s:ℝ)+2) * unitScale s n * unitScale (s+2) n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [unitScale, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    pow_succ (n:ℝ)]
  field_simp
  ring

private def constant (k : ℕ) : ℝ :=
  let s := ((k+w.model.degreeShift : ℕ) : ℝ)
  s/(s+1) * mass w.model (k-1+w.model.rowShift) * mass w.model (k+1+w.model.rowShift) /
    mass w.model (k+w.model.rowShift)^2

private theorem word_ratio (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hi : 0 < w.words n k) :
    w.words n (k-1) * w.words n (k+1) / w.words n k^2 =
      constant w k *
        (scaled w n (k-1)*scaled w n (k+1)/(scaled w n k*scaled w n k)) := by
  let s := k-1+w.model.degreeShift
  have h₀ := mass_pos w.model (k-1+w.model.rowShift)
  have h₁ := mass_pos w.model (k+w.model.rowShift)
  have h₂ := mass_pos w.model (k+1+w.model.rowShift)
  have h₃ : 0 < unitScale s n := by unfold unitScale; positivity
  have h₄ : 0 < unitScale (s+2) n := by unfold unitScale; positivity
  unfold constant scaled
  dsimp only
  rw [show k+w.model.degreeShift=s+1 by dsimp [s];omega,
      show k+1+w.model.degreeShift=s+2 by dsimp [s];omega,
      ← sq, div_pow, mul_pow, scale_ratio s n hn,
      show (↑(s+1:ℕ) : ℝ)+1 = (s:ℝ)+2 by push_cast;ring, Nat.cast_add, Nat.cast_one]
  change _ = _ * ((unitScale s n * _ / _) * _ / _)
  field_simp

def bend (k : ℕ) : ℝ :=
  wordDeficit w (k-1) + wordDeficit w (k+1) - (wordDeficit w k + wordDeficit w k)

/-- The difference from the column limit is an exact multiple of
the deviation of the normalized product from one. -/
theorem gap_scaled (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hi : 0 < w.words n k) :
    let g := column w.model (w.correction false) k
    w.gap false n k - g = ((k:ℝ)+1-g) *
      (1 - scaled w n (k-1)*scaled w n (k+1)/(scaled w n k*scaled w n k)) := by
  have h := ((words_near w (k-1)).mul (words_near w (k+1))).div
    ((words_near w k).mul (words_near w k))
  have eq : column w.model (w.correction false) k = ((k:ℝ)+1)*(1-constant w k) := by
    apply tendsto_nhds_unique (w.gap_tendsto false k hk)
    have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (h.1.const_mul (constant w k))).const_mul ((k:ℝ)+1)
    rw [mul_one] at ha
    apply ha.congr'
    filter_upwards [eventually_ge_atTop 1,w.supported_eventually k] with m hm hm'
    simp only [Family.gap,Bool.false_eq_true,if_false,word_ratio w k m hk hm hm']
  simp only [eq,Family.gap,Bool.false_eq_true,if_false,word_ratio w k n hk hn hi]
  ring

theorem gap_first (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (n:ℝ)*(w.gap false n k - column w.model (w.correction false) k))
      atTop (𝓝 (((k:ℝ)+1 - column w.model (w.correction false) k) * bend w k)) := by
  have h := ((words_near w (k-1)).mul (words_near w (k+1))).div
    ((words_near w k).mul (words_near w k))
  apply (h.2.const_mul ((k:ℝ)+1-column w.model (w.correction false) k)).congr'
  filter_upwards [eventually_ge_atTop 1,w.supported_eventually k] with n hn hi
  rw [gap_scaled w k n hk hn hi]
  ring

end Patterns.Weighted.Eventual
