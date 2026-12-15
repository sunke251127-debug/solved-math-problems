import Patterns.ConvBoundary

/-! The exact slack in the scaled inequality for a pair of equality profiles. -/

noncomputable section
namespace Patterns.Conv
open Finset

/-- The difference of the two sides of the desired inequality. -/
def slack (s t c : ℝ) (P Q : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+s+t+1-c) * bracket P Q f (n+1) (n+1) -
    ((n:ℝ)+s+t+1) * bracket P Q f (n+2) n

def mass (a b f : ℕ → ℝ) (n i k : ℕ) : ℝ :=
  row a b n i * row a b n k * f (i+k)

def remainder (h : ℕ → ℕ → ℝ) (a b f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), mass a b f n i k * (h (i+1) k-h i k)

private def used (h : ℕ → ℕ → ℝ) (a b f : ℕ → ℝ) (n i k : ℕ) : ℝ :=
  mass a b f n (i+1) k * h (i+1) k + mass a b f n i k * (1-h (i+1) k)

namespace Flow

variable {n : ℕ} {s t c : ℝ} {a b r u : ℕ → ℝ} {h : ℕ → ℕ → ℝ}

private theorem used_add (v : Flow n r u h) (a b f : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ k ∈ range (n+1), used h a b f n i k) +
      remainder h a b f n = bracket (paired a) (paired b) f (n+1) (n+1) := by
  let X i k := mass a b f n i k * h i k
  let Y i k := mass a b f n i k * (1-h (i+1) k)
  have hx : (∑ i ∈ range n, ∑ k ∈ range (n+1), X (i+1) k) =
      ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), X i k := by
    rw [sum_range_succ' (fun i => ∑ k ∈ range (n+1), X i k)]
    have hz : ∑ k ∈ range (n+1), X 0 k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      simp only [X, v.low k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_zero]
    rw [hz, add_zero]
  have hy : (∑ i ∈ range n, ∑ k ∈ range (n+1), Y i k) =
      ∑ i ∈ range (n+1), ∑ k ∈ range (n+1), Y i k := by
    rw [sum_range_succ (fun i => ∑ k ∈ range (n+1), Y i k)]
    have hz : ∑ k ∈ range (n+1), Y n k = 0 := by
      refine sum_eq_zero fun k hk => ?_
      simp only [Y, v.high k (Nat.le_of_lt_succ (mem_range.mp hk)), sub_self, mul_zero]
    rw [hz, add_zero]
  change (∑ i ∈ range n, ∑ k ∈ range (n+1), (X (i+1) k + Y i k)) + _ = _
  simp only [sum_add_distrib, hx, hy]
  unfold remainder bracket
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp only [X, Y, paired, mass, row, Nat.add_sub_cancel]
  ring

private theorem increment {i k : ℕ} (p : Profile s c a) (q : Profile t c b)
    (h : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (hi : i < n) :
    row a b (n-1) i * row a b n k *
        (h (i+1) k * kernel s t a b f n (i+1) (i+k) +
          (1-h (i+1) k) * kernel s t a b f n i (i+k)) -
    row a b (n-1) i * row a b n k * kernel s t a b f (n-1) i (i+k) =
      (1-c) * used h a b f n i k := by
  have h1 : row a b (n-1) i * (score s a (i+1) - score s a i) =
      (1-c) * row a b n (i+1) := by
    rw [row, row, show n-(i+1) = n-1-i by omega]
    linarith only [congrArg (fun v => v*b (n-1-i)) (p.score_step i)]
  have h2 : row a b (n-1) i * (score t b (n-i) - score t b (n-1-i)) =
      (1-c) * row a b n i := by
    rw [row, row, show n-i = n-1-i+1 by omega]
    linarith only [congrArg (fun v => a i * v) (q.score_step (n-1-i))]
  simp only [kernel, used, mass, show n-(i+1) = n-1-i by omega, show i+1+k = i+k+1 by omega]
  linarith only [congrArg (fun v => v*row a b n k*h (i+1) k*f (i+k+1)) h1,
    congrArg (fun v => v*row a b n k*(1-h (i+1) k)*f (i+k)) h2]

variable (v : Flow n (rate a) (fun i => rate b (n-i)) h)
variable (p : Profile s c a) (q : Profile t c b)
include v p q

theorem flux_sub (f : ℕ → ℝ) (hn : 0 < n) :
    flux s t a b f n n - flux s t a b f (n-1) (n+1) =
      (1-c) * (bracket (paired a) (paired b) f (n+1) (n+1) - remainder h a b f n) := by
  rw [← v.used_add a b f, add_sub_cancel_right]
  unfold flux
  simp only [Nat.add_sub_cancel, Nat.sub_add_cancel hn]
  rw [v.transport p q, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => increment p q h f (mem_range.mp hi)

theorem slack_eq (f : ℕ → ℝ) (hn : 0 < n) :
    slack s t c (paired a) (paired b) f n =
      (1-c) * remainder h a b f n + (edge s t a b f n (n+1) - edge s t a b f (n+1) n) := by
  have hm := p.flux_eq q f (n-1) (n+1)
  rw [Nat.sub_add_cancel hn, show n-1+2 = n+1 by omega, Nat.cast_sub hn, Nat.cast_one] at hm
  unfold slack
  linarith only [hm, p.flux_eq q f n n, v.flux_sub p q f hn]

theorem slack_ge (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hn : 0 < n) :
    (1-c) * remainder h a b f n ≤ slack s t c (paired a) (paired b) f n := by
  rw [v.slack_eq p q f hn]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (p.edge_mono q f hf n))

theorem piece_nn (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i k : ℕ) (hi : i ≤ n) (hk : k ≤ n) :
    0 ≤ mass a b f n i k * (h (i+1) k - h i k) :=
  mul_nonneg (mul_nonneg (mul_pos (p.row_pos q _ _) (p.row_pos q _ _)).le (hf _))
    (sub_nonneg.mpr (v.step i hi k hk))

theorem remainder_nn (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ remainder h a b f n := by
  refine sum_nonneg fun i hi => sum_nonneg fun k hk => ?_
  exact v.piece_nn p q f hf i k (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hk))

theorem remainder_pos (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i k : ℕ) (hi : i ≤ n) (hk : k ≤ n)
    (hh : h i k < h (i+1) k) (hF : 0 < f (i+k)) : 0 < remainder h a b f n := by
  have hx (j) (hj : j ∈ range (n+1)) (l) (hl : l ∈ range (n+1)) :=
    v.piece_nn p q f hf j l (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hl))
  have hei := mem_range.mpr (Nat.lt_succ_of_le hi)
  refine sum_pos' (fun j hj => sum_nonneg (hx j hj)) ⟨i, hei, ?_⟩
  refine sum_pos' (hx i hei) ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
  exact mul_pos (mul_pos (mul_pos (p.row_pos q _ _) (p.row_pos q _ _)) hF)
    (sub_pos.mpr hh)

end Flow

theorem slack_zero (s t c : ℝ) (P Q : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    slack s t c P Q f 0 = (s+t+1-c) * (P 0 0 * Q 0 0 * f 0) := by
  simp [slack, bracket]

namespace Profile
variable {n : ℕ} {s t c : ℝ} {a b : ℕ → ℝ} (p : Profile s c a) (q : Profile t c b)
include p q

theorem slack_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ slack s t c (paired a) (paired b) f n := by
  cases n with
  | zero =>
    rw [slack_zero, paired, paired]
    exact mul_nonneg (by linarith [p.one, p.shift, q.shift] : 0 ≤ s+t+1-c) (mul_nonneg
      (mul_pos (mul_pos (p.pos _) (p.pos _)) (mul_pos (q.pos _) (q.pos _))).le (hf _))
  | succ n =>
    obtain ⟨h, v⟩ := p.has_flow q (n+1)
    exact (mul_nonneg (sub_nonneg.mpr p.one) (v.remainder_nn p q f hf)).trans
      (v.slack_ge p q f hf (by omega))

theorem slack_pos {d : ℕ} (hc : 0 < c) (h1 : c < 1) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hd : 0 < d) (hdn : d < 2*n) (hF : 0 < f d) :
    0 < slack s t c (paired a) (paired b) f n := by
  have g := p.geometry q hc n
  have v := g.flow
  refine lt_of_lt_of_le (mul_pos (sub_pos.mpr h1) ?_) (v.slack_ge p q f hf (by omega))
  by_cases e : d ≤ n
  · apply v.remainder_pos p q f hf 0 d (by omega) e
    · rw [v.low _ e]
      exact g.split_first hd e
    · simpa using hF
  · apply v.remainder_pos p q f hf n (d-n) le_rfl (by omega)
    · rw [v.high _ (by omega)]
      exact g.split_last (by omega)
    · rwa [show n+(d-n) = d by omega]

end Profile
end Patterns.Conv
