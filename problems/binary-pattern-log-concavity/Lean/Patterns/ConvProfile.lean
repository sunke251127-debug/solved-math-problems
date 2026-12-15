import Patterns.ConvSecant

/-! Equality cases for a prescribed shift and scaled gap. -/

noncomputable section
namespace Patterns.Conv

/-- A positive profile attaining the bound at every interior index. -/
structure Profile (s c : ℝ) (a : ℕ → ℝ) : Prop where
  shift : 0 ≤ s
  gap : 0 ≤ c
  one : c ≤ 1
  pos : ∀ i, 0 < a i
  eqn : ∀ i : ℕ, ((i:ℝ)+s+2) * (a i * a (i+2)) =
    ((i:ℝ)+s+2-c) * a (i+1)^2

def reference (s c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | i+2 => (((i:ℝ)+s+2-c) * reference s c (i+1)^2) /
      (((i:ℝ)+s+2) * reference s c i)

theorem reference_profile {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Profile s c (reference s c) := by
  have hp : ∀ i, 0 < reference s c i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => exact zero_lt_one
      | 1 => exact zero_lt_one
      | j+2 =>
        have hp := ih j (by omega)
        have hq := ih (j+1) (by omega)
        have ht : 0 < (j:ℝ)+s+2-c := by linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [reference]
        positivity
  refine ⟨hs, hc, hc1, hp, ?_⟩
  intro i
  have h := hp i
  have hf : 0 < (i:ℝ)+s+2 := by positivity
  conv_lhs => rhs; rhs; rw [reference]
  field_simp

/-- Left and right rates. Score zero has no predecessor. -/
def rate (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => a i / a (i+1)

def score (s : ℝ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i:ℝ)+s+1) * a (i+1) / a i

namespace Profile

variable {s t c : ℝ} {a b : ℕ → ℝ} (p : Profile s c a)
include p

theorem tail : Profile (s+1) c (fun i => a (i+1)) := by
  refine ⟨by linarith [p.shift], p.gap, p.one, fun _ => p.pos _, ?_⟩
  intro i
  have he := p.eqn (i+1)
  push_cast at he
  linarith only [he]

theorem score_step (i : ℕ) :
    a i * (score s a (i+1) - score s a i) = (1-c)*a (i+1) := by
  have h := p.pos i
  have h' := p.pos (i+1)
  simp only [score, Nat.cast_add, Nat.cast_one]
  field_simp
  linarith only [p.eqn i]

theorem rate_step (i : ℕ) :
    ((i:ℝ)+s+2-c) * (rate a (i+2)-rate a (i+1)) = c * rate a (i+1) := by
  have h := p.pos (i+1)
  have h' := p.pos (i+2)
  rw [rate, rate]
  field_simp
  linarith only [p.eqn i]

theorem rate_pos (i : ℕ) : 0 < rate a (i+1) := div_pos (p.pos _) (p.pos _)

private theorem factor (i : ℕ) : 0 < (i:ℝ)+s+2-c := by
  linarith [p.shift, p.one, Nat.cast_nonneg (α := ℝ) i]

theorem rate_mono : Monotone (rate a) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact (p.rate_pos 0).le
  | succ i =>
    have h := mul_nonneg p.gap (p.rate_pos i).le
    rw [← p.rate_step] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (p.factor i))

theorem rate_strict (hc : 0 < c) : StrictMono (rate a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => exact p.rate_pos 0
  | succ i =>
    have h := mul_pos hc (p.rate_pos i)
    rw [← p.rate_step] at h
    exact sub_pos.mp (pos_of_mul_pos_right h (p.factor i).le)

theorem rate_flat (hc : c = 0) (i : ℕ) (hi : 0 < i) :
    rate a i = rate a 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have h : rate a (j+2) - rate a (j+1) = 0 := by
        apply (mul_eq_zero.mp (show ((j:ℝ)+s+2-c) * (rate a (j+2) - rate a (j+1)) = 0 by
          rw [p.rate_step, hc, zero_mul])).resolve_left (p.factor j).ne'
      exact (sub_eq_zero.mp h).trans (ih (by omega))

theorem rate_concave : Antitone (fun i => rate a (i+1) - rate a i) := by
  apply antitone_nat_of_succ_le
  intro i
  dsimp
  cases i with
  | zero =>
    rw [show rate a 0 = 0 from rfl, sub_zero]
    apply le_of_mul_le_mul_left _ (p.factor 0)
    rw [p.rate_step]
    apply mul_le_mul_of_nonneg_right _ (p.rate_pos _).le
    linarith [p.shift, p.one]
  | succ i =>
    apply le_of_mul_le_mul_left _ (p.factor (i+1))
    rw [p.rate_step]
    have h := sub_nonneg.mpr (p.rate_mono (Nat.le_succ (i+1)))
    push_cast
    linarith only [p.rate_step i, mul_nonneg (sub_nonneg.mpr p.one) h]

theorem geometry (q : Profile t c b) (hc : 0 < c) (n : ℕ) :
    Geometry n (rate a) (fun i => rate b (n-i)) := by
  refine ⟨rfl, by simp [rate], ?_, ?_, ?_, ?_⟩
  · intro i k h _
    exact p.rate_strict hc h
  · intro i k h hk
    exact q.rate_strict hc (by omega : n-k < n-i)
  · intro i k h _
    exact p.rate_concave h
  · intro i k h hk
    have he := q.rate_concave (show n-(k+1) ≤ n-(i+1) by omega)
    dsimp only at he ⊢
    rw [show n-(k+1)+1 = n-k by omega, show n-(i+1)+1 = n-i by omega] at he
    exact he

theorem cross {i j : ℕ} (h : i ≤ j) : a i * a (j+1) ≤ a (i+1) * a j := by
  have he := p.rate_mono (Nat.succ_le_succ h)
  rw [rate, rate] at he
  linarith only [(div_le_div_iff₀ (p.pos _) (p.pos _)).mp he]

end Profile
end Patterns.Conv
