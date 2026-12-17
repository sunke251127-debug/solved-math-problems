import Patterns.WeightedFamily

/-! Group marked dimers and inclusion-exclusion terms by the total number
of length-p shifts. A row needs at most floor(n / p) such shifts. -/

noncomputable section
namespace Patterns.Weighted.LongRow
open Finset

def term (z : ℝ) (n a s r d j : ℕ) : ℝ :=
  (-1 : ℝ)^(d-j) * z^j * d.choose j * (r-j).choose d * shifted n (s+r-2*j) a

def layer (z : ℝ) (n a s r d : ℕ) : ℝ :=
  ∑ j ∈ range (d+1), term z n a s r d j

private theorem top (z : ℝ) (n a s r d : ℕ) :
    term z n a s r d (d+1) = 0 := by
  simp [term]

private theorem split_term (z : ℝ) (n a s r d j : ℕ) (hj : j ≤ d+1) :
    term z n a s (r+2) (d+1) j =
      term z n a (s+1) (r+1) (d+1) j - term z n a (s+1) (r+1) d j +
      if j = 0 then 0 else z * term z n a s r d (j-1) := by
  by_cases h : r+1 < j
  · have hd : 0 < d := by omega
    simp only [term,Nat.choose_eq_zero_of_lt (show r+2-j < d+1 by omega),
      Nat.choose_eq_zero_of_lt (show r+1-j < d+1 by omega),
      Nat.choose_eq_zero_of_lt (show r+1-j < d by omega),
      Nat.choose_eq_zero_of_lt (show r-(j-1) < d by omega)]
    simp
  have hs : s+(r+2) = s+1+(r+1) := by omega
  cases j with
  | zero =>
    simp only [term, Nat.sub_zero, if_true, Nat.choose_zero_right, hs,
      Nat.choose_succ_succ' (r+1) d, Nat.cast_add, pow_succ]
    ring
  | succ j =>
    have hv : s+1+(r+1)-2*(j+1) = s+r-2*j := by omega
    simp only [term, hs, hv, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
      show r+2-(j+1) = r-j+1 by omega, show r+1-(j+1) = r-j by omega,
      show d+1-(j+1) = d-j by omega, Nat.choose_succ_succ' (r-j) d,
      Nat.choose_succ_succ' d j, Nat.cast_add, pow_succ z j]
    by_cases h' : j = d
    · subst j
      simp
      ring
    · rw [show d-j=d-(j+1)+1 by omega, pow_succ]
      ring

theorem layer_step (z : ℝ) (n a s r d : ℕ) :
    layer z n a s (r+2) (d+1) = layer z n a (s+1) (r+1) (d+1) -
      layer z n a (s+1) (r+1) d + z * layer z n a s r d := by
  have h : (∑ j ∈ range (d+1+1), if j = 0 then 0 else z * term z n a s r d (j-1))
      = z * layer z n a s r d := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, if_true,
      add_zero, layer, mul_sum]
  have h' : ∑ j ∈ range (d+1+1), term z n a (s+1) (r+1) d j =
      layer z n a (s+1) (r+1) d := by
    rw [sum_range_succ, top, add_zero, layer]
  unfold layer at *
  rw [← h, ← h', ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun j hj => split_term z n a s r d j (by simp at hj; omega))

def table (z : ℝ) (n p g a s r : ℕ) : ℝ :=
  ∑ d ∈ range (g+1), layer z n (a+p*d) s r d

private theorem layer_zero (z : ℝ) (n a s r : ℕ) :
    layer z n a s r 0 = shifted n (s+r) a := by simp [layer, term]

private theorem layer_out (z : ℝ) (n a s r d : ℕ) (h : n < a) :
    layer z n a s r d = 0 := by simp [layer,term,shifted,not_le.mpr h]

private theorem table_step (z : ℝ) (n p g a s r : ℕ) (hg : n < p*(g+1)) :
    table z n p g a s (r+2) =
      table z n p g a (s+1) (r+1) - table z n p g (a+p) (s+1) (r+1) +
      z * table z n p g (a+p) s r := by
  have ext (i j : ℕ) :
      table z n p g a i j =
        (∑ d ∈ range (g+1), layer z n (a+p+p*d) i j (d+1)) + shifted n (i+j) a := by
    have e : table z n p g a i j =
        ∑ d ∈ range (g+1+1), layer z n (a+p*d) i j d := by
      rw [sum_range_succ, layer_out _ _ _ _ _ _ (by omega), add_zero, table]
    rw [e, sum_range_succ',layer_zero,Nat.mul_zero,Nat.add_zero]
    congr 1
    exact sum_congr rfl (fun d _ => by rw [Nat.mul_succ]; congr 1; omega)
  rw [ext s (r+2),ext (s+1) (r+1), show s+(r+2)=s+1+(r+1) by omega]
  simp only [layer_step, sum_add_distrib, sum_sub_distrib, ← mul_sum, table]
  ring

private theorem table_initial (z : ℝ) (n p g a s : ℕ) (hg : n < p*(g+1)) :
    table z n p g a s 0 = shifted n s a ∧
    table z n p g a s 1 = shifted n (s+1) a - shifted n (s+1) (a+p) := by
  have h (r : ℕ) (hr : r ≤ 1) :
      table z n p g a s r = layer z n (a+p) s r 1 + shifted n (s+r) a := by
    have e : table z n p g a s r =
        ∑ d ∈ range (g+1+1), layer z n (a+p*d) s r d := by
      rw [sum_range_succ, layer_out _ _ _ _ _ _ (by omega), add_zero, table]
    rw [e, sum_range_succ',layer_zero,Nat.mul_zero,Nat.add_zero,
        sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro d hd hd0
      have hv (j : ℕ) : (r-j).choose (d+1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [layer,term,hv]
  rw [h 0 (by decide),h 1 (by decide)]
  simp [layer,term,sum_range_succ]
  ring

private theorem shifted_sum (m : Model) (n p a s r : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ range p, row (bare m) p s n r (a+i+1)) =
      row (bare m) p (s+1) n r a - row (bare m) p (s+1) n r (a+p) := by
  have zero : row (bare m) p (s+1) 0 r 0 = 0 := by
    simpa only [Nat.succ_ne_zero,and_false,if_false] using plain_init m p r (s+1) hp
  have step (b : ℕ) : row (bare m) p s n r (b+1) =
      row (bare m) p (s+1) n r b - row (bare m) p (s+1) n r (b+1) := by
    rw [row_shift (bare m) p s n r (b+1),row_shift (bare m) p (s+1) n r b,
      row_shift (bare m) p (s+1) n r (b+1)]
    by_cases h : b+1 ≤ n
    · rw [if_pos h, if_pos (show b ≤ n by omega), if_pos h,
        show n-b=n-(b+1)+1 by omega, row_pascal]
      ring
    · rw [if_neg h, if_neg h]
      split
      · rw [show n-b=0 by omega,zero,sub_zero]
      · simp
  simp only [step]
  exact Finset.sum_range_sub' (fun i => row (bare m) p (s+1) n r (a+i)) p |>.trans
    (by simp)

theorem bare_eq_table (m : Model) (n p g a s r : ℕ) (hp : 1 ≤ p) (hg : n < p*(g+1)) :
    row (bare m) p s n r a = table m.z n p g a s r := by
  induction r using Nat.strong_induction_on generalizing a s with
  | h r ih =>
    match r with
    | 0 => rw [row, (table_initial m.z n p g a s hg).1]
    | 1 =>
      rw [row, (table_initial m.z n p g a s hg).2]
      have h := shifted_sum m n p a s 0 hp
      simp only [row] at h
      simp [bare, h]
    | r+2 =>
      rw [row, shifted_sum m n p a s (r+1) hp, table_step _ _ _ _ _ _ _ hg,
        ih (r+1) (by omega), ih (r+1) (by omega), ih r (by omega)]
      rfl

theorem words_table (w : Family) (n k g : ℕ) (hn : 1 ≤ n)
    (hg : n < (w.a+w.b)*(g+1)) :
    w.words n k =
      let A := table w.z (n-w.offset) (w.a+w.b) g 0 (k+w.model.degreeShift)
      A (k+w.model.rowShift) +
        (if k+w.model.rowShift = 0 then 0 else w.model.boundary*A (k+w.model.rowShift-1)) := by
  have ho : w.offset ≤ n := by unfold Family.offset; split <;> omega
  have hx : n-w.offset < (w.a+w.b)*(g+1) := by omega
  rw [w.words_eq_entry n k hn,entry,row_shift,if_pos ho,row_decomp]
  simp only [plain,bare_eq_table _ _ _ g _ _ _ w.hp hx]
  rfl

end Patterns.Weighted.LongRow
