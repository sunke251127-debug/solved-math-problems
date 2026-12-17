import Patterns.LengthLinear

/-! The exact admissible slopes for simultaneous arithmetic
progressions of the total length and number of parts. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

private def chunk (u v t k : ℕ) := ∏ i ∈ range (t*k), (((t*v:ℕ):ℝ)+i)/(((t*u:ℕ):ℝ)+i)

private theorem chunk_pos {u v : ℕ} (hu : 1 ≤ u) (hv : u < v)
    (t k : ℕ) (ht : 0 < t) : 0 < chunk u v t k := by
  have hu' : 0 < u := hu
  have hv' := hu'.trans hv
  unfold chunk
  generalize t*k = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ]
    exact mul_pos ih (by positivity)

private theorem append_group (u v t k : ℕ) :
    chunk u v t (k+1) = chunk u v t k *
      ∏ j ∈ range t, ((t:ℝ)*(v+k)+j)/(t*(u+k)+j) := by
  unfold chunk
  rw [Nat.mul_succ,prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [Nat.cast_add,Nat.cast_mul,mul_add,add_assoc]

private theorem local_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((2*b)/(2*a)*((2*b+1)/(2*a+1)))^2 <
    (b/a)*((3*b)/(3*a)*((3*b+1)/(3*a+1))*((3*b+2)/(3*a+2))) := by
  have hb := ha.trans hab
  field_simp
  nlinarith only [hab,pow_lt_pow_left₀ hab ha.le (by decide : (2:ℕ) ≠ 0)]

private theorem at_stride {u v : ℕ} (hu : 1 ≤ u) (hv : u < v) (k : ℕ) :
    (∏ i ∈ range 2, ((2:ℝ)*(v+k)+i)/(2*(u+k)+i))^2 <
    (∏ i ∈ range 1, ((1:ℝ)*(v+k)+i)/(1*(u+k)+i)) *
    (∏ i ∈ range 3, ((3:ℝ)*(v+k)+i)/(3*(u+k)+i)) := by
  have ht := local_strict (by exact_mod_cast (show 0 < u+k by omega) : 0 < (u:ℝ)+k)
    (by exact_mod_cast (show u+k < v+k by omega) : (u:ℝ)+k < v+k)
  simpa [prod_range_succ,div_mul_div_comm] using ht

private theorem product_strict {u v : ℕ} (hu : 1 ≤ u) (hv : u < v) (k : ℕ) :
    chunk u v 2 (k+1)^2 < chunk u v 1 (k+1) * chunk u v 3 (k+1) := by
  have hx (i : ℕ) : chunk u v 2 i ^ 2 ≤ chunk u v 1 i * chunk u v 3 i →
      chunk u v 2 (i+1)^2 < chunk u v 1 (i+1) * chunk u v 3 (i+1) := by
    intro hi
    rw [append_group,append_group,append_group,mul_pow,mul_mul_mul_comm (chunk u v 1 i)]
    have hf := mul_lt_mul_of_pos_left (at_stride hu hv i)
      (pow_pos (chunk_pos hu hv 2 i (by decide)) 2)
    norm_num only [Nat.cast_ofNat,Nat.cast_one] at hf ⊢
    exact hf.trans_le (mul_le_mul_of_nonneg_right hi
      (le_of_lt (lt_of_le_of_lt (sq_nonneg _) (at_stride hu hv i))))
  induction k with
  | zero => exact hx 0 (by simp [chunk])
  | succ k ih => exact hx _ ih.le

theorem linear_failure {u v : ℕ} (hu : 1 ≤ u) (hv : u < v) :
    normalized linearPart (2*v) (2*u)^2 <
      normalized linearPart v u * normalized linearPart (3*v) (3*u) := by
  rw [linear_normalized _ _ (by omega) (by omega),linear_normalized _ _ hu (by omega),
    linear_normalized _ _ (by omega) (by omega)]
  obtain ⟨k,hk⟩ : ∃ k, u=k+1 := ⟨u-1,by omega⟩
  have ht := product_strict hu hv k
  rw [← hk] at ht
  simpa only [chunk,one_mul] using ht

theorem directions_iff (u v : ℕ) (hu : 1 ≤ u) :
    (∀ m : Coeffs, Kernel m → ∀ s n : ℕ, 1 ≤ s → s ≤ n → s+2*u ≤ n+2*v →
      normalized m n s * normalized m (n+2*v) (s+2*u) ≤ normalized m (n+v) (s+u)^2) ↔
    v ≤ u := by
  constructor
  · intro h
    by_contra! hv
    have ht := h linearPart linear_kernel u v hu hv.le (by omega)
    rw [show v+2*v=3*v by omega,show u+2*u=3*u by omega,
      show v+v=2*v by omega,show u+u=2*u by omega] at ht
    exact (linear_failure hu hv).not_ge ht
  · exact fun hv _ hm _ _ hs _ hn => hm.line hs u v hv hn

end Patterns.Length
