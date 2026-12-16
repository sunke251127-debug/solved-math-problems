import Patterns.TiltRatios

/-! Finite completion of a prefix. Continue the forward ratios by a
straight line and stop at their first nonpositive value. Simply cutting
off the original reference could destroy convexity at the new end. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m k i : ℕ} {f q : Coeffs}

private def line (q : Coeffs) (k i : ℕ) :=
  if i < k then q i else q k - ((i:ℝ)-k)*(q k-q (k+1))

private theorem line_eq (hi : i ≤ k+1) : line q k i = q i := by
  unfold line
  split
  · rfl
  · rcases (show i=k ∨ i=k+1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring

private theorem line_step (hi : k ≤ i) : 2*line q k (i+1) = line q k i + line q k (i+2) := by
  simp only [line,if_neg (not_lt.mpr hi),if_neg (by omega : ¬i+1<k),
    if_neg (by omega : ¬i+2<k)]
  push_cast
  ring

private theorem line_curved (hq : ∀ i, Curved q i) (k i : ℕ) : Curved (line q k) i := by
  rcases lt_or_ge i k with h|h
  · unfold Curved
    rw [line_eq (by omega : i+1 ≤ k+1),line_eq (by omega : i ≤ k+1),
      line_eq (by omega : i+2 ≤ k+1)]
    exact hq i
  · exact (line_step h).le

private theorem stop (hf : InfiniteRef f) (k : ℕ) :
    ∃ m, k+2 ≤ m ∧ (∀ i, i < m → 0 < line (rightRatio f) k i) ∧
      line (rightRatio f) k m ≤ 0 := by
  classical
  let q := rightRatio f
  have hp (i : ℕ) : 0 < q i := div_pos (hf.pos _) (hf.pos _)
  have hd : 0 < q k-q (k+1) := sub_pos.mpr (hf.decreasing k)
  have he : ∃ m, line q k m ≤ 0 := by
    obtain ⟨m,hm⟩ := exists_nat_gt (q k/(q k-q (k+1)) + k)
    have hu : (k:ℝ) < m := (lt_add_of_pos_left _ (div_pos (hp k) hd)).trans hm
    have hk : k < m := by exact_mod_cast hu
    refine ⟨m,?_⟩
    rw [line,if_neg hk.not_gt,sub_nonpos]
    exact (div_lt_iff₀ hd).mp (by linarith only [hm] : q k/(q k-q (k+1)) < m-(k:ℝ)) |>.le
  let m := Nat.find he
  have hv : line q k m ≤ 0 := Nat.find_spec he
  refine ⟨m,?_,fun i hi => lt_of_not_ge (Nat.find_min he hi),hv⟩
  by_contra! h
  rw [line_eq (by omega : m ≤ k+1)] at hv
  exact (hp m).not_ge hv

private def fromRatios (v : ℝ) (q : Coeffs) (m : ℕ) : Coeffs
  | 0 => v
  | i+1 => if i < m then fromRatios v q m i * q i else 0

private theorem from_base {v : ℝ} (hv : 0 < v) (hq : ∀ i, i < m → 0 < q i) :
    Base m (fromRatios v q m) := by
  constructor
  · intro i hi
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [fromRatios,if_pos (by omega : i < m)]
      exact mul_pos (ih (by omega)) (hq _ (by omega))
  · rintro (_|i) hi
    · omega
    · rw [fromRatios,if_neg (by omega : ¬i < m)]

private theorem reciprocal {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 2*y=x+z) : 2*y⁻¹ ≤ x⁻¹+z⁻¹ := by
  field_simp
  linarith only [sq_nonneg (x-z),congrArg (fun a => a*(x+z)) he]

/-- Preserve every coefficient through k+2, with some finite terminal
index m that may be larger. No estimate of m is needed. -/
theorem InfiniteRef.complete (hf : InfiniteRef f) (k : ℕ) :
    ∃ m, k+2 ≤ m ∧ ∃ F, Ref m F ∧ ∀ i ≤ k+2, F i=f i := by
  obtain ⟨m,hm,hp,hz⟩ := stop hf k
  let q := line (rightRatio f) k
  let F := fromRatios (f 0) q m
  have hF : Base m F := from_base (hf.pos _) hp
  have pre (i : ℕ) (hi : i ≤ k+2) : F i=f i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change fromRatios (f 0) q m (i+1)=_
      rw [fromRatios,if_pos (by omega : i < m),show fromRatios (f 0) q m i=f i from
        ih (by omega),show q i=rightRatio f i from line_eq (by omega),rightRatio,
        mul_div_cancel₀ _ (hf.pos _).ne']
  have rat (i : ℕ) (hi : i < m) : rightRatio F i=q i := by
    change fromRatios (f 0) q m (i+1)/F i=_
    rw [fromRatios,if_pos hi,show fromRatios (f 0) q m i=F i from rfl,
      mul_div_cancel_left₀ _ (hF.pos i hi.le).ne']
  have eq (i : ℕ) (hi : i ≤ k+2) : leftRatio F i=leftRatio f i := by
    simp only [leftRatio,prev,pre i hi,pre (i-1) (by omega)]
  refine ⟨m,hm,F,ref_of_ratios hF ?_ ?_,pre⟩
  · intro i hi
    have h := line_curved hf.up k i
    change 2*q (i+1) ≤ q i+q (i+2) at h
    unfold Curved
    rw [rat (i+1) (by omega),rat i (by omega)]
    apply h.trans
    apply add_le_add_right
    rcases hi.eq_or_lt with e|e
    · rw [e,rightRatio,hF.off _ (by omega : m < m+1),zero_div]
      exact hz
    · exact (rat _ e).ge
  · intro i hi
    rcases le_or_gt i k with h|h
    · unfold Curved
      rw [eq (i+1) (by omega),eq i (by omega),eq (i+2) (by omega)]
      exact hf.down _
    · cases i with
      | zero => omega
      | succ i =>
        unfold Curved
        rw [ratio_inverse,ratio_inverse F i,ratio_inverse F (i+2),
          rat (i+1) (by omega),rat i (by omega),rat (i+2) (by omega)]
        exact reciprocal (hp _ (by omega)) (hp _ (by omega)) (hp _ (by omega))
          (line_step (by omega))

end Patterns.Relative
