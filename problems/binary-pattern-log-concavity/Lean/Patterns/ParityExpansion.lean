import Patterns.ParityLimit

/-! Evaluate the tilted polynomial by retaining one parity of
the binomial expansion. The contrast parameter is (1-x)/(1+x)
for a ratio x of word lengths. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

def sgn (u : Bool) : ℝ := if u then -1 else 1
def contrast (x : ℝ) := (1-x)/(1+x)
def fraction (q : ℝ) := (1-q)/(1+q)

private theorem parity_factor (i : ℕ) (u : Bool) :
    1+sgn u * (-1:ℝ)^i=if i%2=u.toNat then 2 else 0 := by
  have h := Nat.mod_add_div i 2
  nth_rw 1 [← h]
  rw [pow_add,pow_mul]
  rcases Nat.mod_two_eq_zero_or_one i with e|e <;> cases u <;> norm_num [sgn,e]

private theorem parity_sum (u : Bool) (l : ℕ) (x : ℝ) :
    (1+x)^l+sgn u*(1-x)^l =
      ∑ i ∈ range (l+1) with i%2=u.toNat, 2*x^i*l.choose i := by
  rw [add_comm (1:ℝ),sub_eq_add_neg,add_comm (1:ℝ),add_pow,add_pow,
    mul_sum,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have he : (-x)^i=(-1:ℝ)^i*x^i := by rw [← mul_pow,neg_one_mul]
  rw [he,one_pow]
  have hh := congrArg (fun z : ℝ => z*x^i*(l.choose i:ℝ)) (parity_factor i u)
  split_ifs at * <;> linarith only [hh]

private theorem raw_sum (u v : Bool) (k : ℕ) (x : ℝ) :
    2*((size u v k).factorial:ℝ)*leading u v x k =
      ∑ i ∈ range (k+1), 2*x^(deg u i)*(size u v k).choose (deg u i) := by
  simp only [leading,poly,convolve,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : deg u i + deg v (k-i) = size u v k := by
    have := mem_range.mp hi
    unfold deg size
    omega
  have hh := Nat.choose_mul_factorial_mul_factorial (by omega : deg u i ≤ size u v k)
  rw [show size u v k - deg u i=deg v (k-i) by omega] at hh
  have ho : ((size u v k).factorial:ℝ) =
      (size u v k).choose (deg u i) * ((deg u i).factorial:ℝ) * ((deg v (k-i)).factorial:ℝ) :=
    by exact_mod_cast hh.symm
  have hp : 0 < ((deg u i).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : 0 < ((deg v (k-i)).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [ho,mass,mass,show x^(deg u i)=(x^2)^i*x^u.toNat by rw [deg,pow_add,pow_mul]]
  field_simp

theorem expansion (u v : Bool) (x : ℝ) (k : ℕ) :
    2*((size u v k).factorial:ℝ)*leading u v x k =
      (1+x)^(size u v k)+sgn u*(1-x)^(size u v k) := by
  rw [raw_sum,parity_sum]
  have hu : u.toNat ≤ 1 := by cases u <;> decide
  have hv : v.toNat ≤ 1 := by cases v <;> decide
  refine sum_bij' (fun i _ => deg u i) (fun i _ => i/2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have := mem_range.mp hi
    simp only [mem_filter,mem_range,deg,size]
    omega
  · intro i hi
    simp only [mem_filter,mem_range,size] at hi
    exact mem_range.mpr (by omega : i/2 < k+1)
  · intro i _
    change deg u i / 2=i
    unfold deg
    omega
  · intro i hi
    simp only [mem_filter,mem_range,size] at hi
    change deg u (i/2)=i
    unfold deg
    omega

theorem contrast_range {x : ℝ} (hx : 0 < x) :
    -1 < contrast x ∧ contrast x < 1 := by
  rw [contrast,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem fraction_pos {q : ℝ} (hl : -1 < q) (hu : q < 1) : 0 < fraction q :=
  div_pos (sub_pos.mpr hu) (by linarith)

theorem contrast_fraction {q : ℝ} (hl : -1 < q) :
    contrast (fraction q)=q := by
  have hh : 0 < 1+q := by linarith
  unfold contrast fraction
  have hn : 0 < 1+(1-q)/(1+q) := by
    have ht : -1 < (1-q)/(1+q) := by rw [lt_div_iff₀ hh]; linarith
    linarith
  field_simp
  ring

theorem leading_formula (u v : Bool) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    leading u v x k = (1+x)^(size u v k) *
      (1+sgn u*(contrast x)^(size u v k)) / (2*((size u v k).factorial:ℝ)) := by
  have hp : 0 < ((size u v k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [eq_div_iff (by positivity),mul_comm,expansion,contrast,div_pow]
  field_simp

end Patterns.Parity
