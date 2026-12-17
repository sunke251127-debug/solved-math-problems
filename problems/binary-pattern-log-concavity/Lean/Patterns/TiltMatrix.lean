import Patterns.WeightedThreeAll

/-! Exact integer evaluation of the gap at a reciprocal weight.
Multiplying the k-th entry by d^(k+a) preserves consecutive ratios. -/

namespace Patterns.Weighted.FiniteRow
open EdgePath EdgePath.Law Finset

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

private def tiles (r i : ℕ) : ℕ :=
  if i ≤ r then i.descFactorial (r-i) / (r-i).factorial else 0

private theorem tiles_eq (r i : ℕ) : tiles r i = T r i := by
  simp only [tiles,T,Nat.choose_eq_descFactorial_div_factorial]

def term (d c : ℕ) : ℕ → ℕ → ℕ
  | 0, i => d^i * tiles 0 i
  | 1, i => d^i * tiles 1 i
  | _+2, 0 => 0
  | r+2, i+1 => d^(i+1) * (tiles (r+1) i + c * tiles r i)

def score (n d c a b k : ℕ) :=
  total (fun i => term d c (k+a) i * ((n-i).descFactorial (k+b) / (k+b).factorial)) (k+a+1)

private theorem plain_scaled (w : Law) (d : ℕ) (hz : (d:ℝ)*w.z=1) (r i : ℕ) :
    (d:ℝ)^r*w.plain r i = (d:ℝ)^i * tiles r i := by
  by_cases h : i ≤ r
  · have hs : (d:ℝ)^r * w.z^(r-i) = (d:ℝ)^i := by
      calc
        _ = (d:ℝ)^i * ((d:ℝ)*w.z)^(r-i) := by
          rw [mul_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le h]
        _ = _ := by rw [hz,one_pow,mul_one]
    rw [Law.plain,tiles_eq,mul_comm (T r i:ℝ),← mul_assoc,hs]
  · rw [w.plain_zero _ _ (Or.inl (by omega))]
    simp [tiles,h]

private theorem term_scaled (w : Law) (d c : ℕ) (hz : (d:ℝ)*w.z=1) (hc : (d:ℝ)*w.c=c)
    (r i : ℕ) : (term d c r i:ℝ)=(d:ℝ)^r*w.tile r i := by
  match r,i with
  | 0,i | 1,i =>
    rw [term,tile,Nat.cast_mul,Nat.cast_pow,plain_scaled w d hz]
  | r+2,0 => simp [term]
  | r+2,i+1 =>
    rw [term,tile]
    push_cast
    rw [pow_succ (d:ℝ) i,← hc,pow_succ (d:ℝ) (r+1)]
    have h := plain_scaled w d hz (r+1) i
    rw [pow_succ] at h ⊢
    linear_combination -(d:ℝ)*h - (d:ℝ)^2*w.c*(plain_scaled w d hz r i)

theorem score_eq (w : Family) (hp : w.a+w.b=1)
    (n d c a b : ℕ) (hn : 1 ≤ n) (hz : (d:ℝ)*w.z=1)
    (hc : (d:ℝ)*w.pathLaw.c=c) (ha : w.model.rowShift+w.offset=a)
    (hb : w.model.degreeShift=b) (k : ℕ) (hk : 1 ≤ k) :
    (score n d c a b k:ℝ)=(d:ℝ)^(k+a)*w.words n k := by
  have hi : w.index k=k+a := by unfold Family.index; omega
  rw [w.weighted_path_count hp n k hn (Or.inl (by omega)),hi,hb,score,total_eq,
    Law.entry,Law.value,Finset.mul_sum]
  simp only [← Nat.choose_eq_descFactorial_div_factorial,Nat.cast_sum,Nat.cast_mul,
    term_scaled w.pathLaw d c hz hc,test,mul_assoc]

end Patterns.Weighted.FiniteRow
