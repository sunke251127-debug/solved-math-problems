import SplitOpt

/-! Exact rational identities for the probability comparison.  Here z and H
are the primary denominators.  In the positive-omission case n=h-1 and
k=l-1, so that 2z=n+b and 2(H-1)=n+b+2k. -/
namespace Screening.Split

def insidePrice (h l : ℚ) :=
  1 + 2*l/(h-1) + l*(l-1)/(h*(h-1))

def outsidePrice (h l H : ℚ) :=
  1 + l/(h-1) + l*(l-1)/(h*(h-1)) +
    l/(2*(H-1))*(1+(l-1)/(h-1))

def bonus (n b k : ℚ) :=
  b/(n+b) + 2*k^2/((n+1)*(n+1+2*k))

variable {n b k : ℚ}

theorem inside_gain (hn : 0 < n) (hb : 1 ≤ b) (hk : 0 ≤ k) :
    bonus n b k ≤ n*((2/n + k/((n+1)*n))-2/(n+b)) := by
  have bp : 0 < b := by linarith
  have h : 2*k^2/((n+1)*(n+1+2*k)) ≤ k/(n+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk (sq_nonneg (n+1))]
  unfold bonus
  refine (add_le_add (show b/(n+b) ≤ 2*b/(n+b) from ?_) h).trans (le_of_eq ?_)
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · field_simp
    ring

theorem outside_gain (hn : 0 < n) (hb : 1 ≤ b) (hk : 0 ≤ k) :
    bonus n b k ≤ n*((1/n + k/((n+1)*n) + (1+k/n)/(n+b+2*k))-2/(n+b)) := by
  have bp : 0 < b := by linarith
  have h : (n-b)/((n+b)*(n+b+2*k)) ≤ 1/(n+1+2*k) := by
    refine le_trans (div_le_div_of_nonneg_right
      (show n-b ≤ n+b by linarith) (by positivity)) ?_
    have eq : (n+b)/((n+b)*(n+b+2*k)) = 1/(n+b+2*k) := by field_simp
    rw [eq]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have d := mul_le_mul_of_nonneg_left
    (sub_le_sub_left h (1/(n+1))) hk
  unfold bonus
  calc
    _ = b/(n+b) + k*(1/(n+1)-1/(n+1+2*k)) := by field_simp; ring
    _ ≤ b/(n+b) + k*(1/(n+1)-(n-b)/((n+b)*(n+b+2*k))) := by
      exact add_le_add (le_refl _) d
    _ = _ := by field_simp; ring

theorem price_gain {l z H p x : ℚ} (hn : 0 < n) (hl : 0 ≤ l)
    (hz : 0 < z) (eq : H=z+l) (h : x ≤ n*(p-1/z)) :
    1/z + l/(H*n)*x ≤ (1+l*p)/H := by
  subst H
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h
    (show 0 ≤ l/((z+l)*n) by positivity))).trans (le_of_eq ?_)
  field_simp
  ring

theorem both_gains (hn : 0 < n) (hb : 1 ≤ b) (hk : 0 ≤ k) :
    let z := (n+b)/2
    let H := z+(k+1)
    let threshold := 1/z + (k+1)/(H*n)*bonus n b k
    threshold ≤ insidePrice (n+1) (k+1) / H ∧
      threshold ≤ outsidePrice (n+1) (k+1) H / H := by
  dsimp only
  have bp : 0 < b := by linarith
  have hz : 0 < (n+b)/2 := by positivity
  have ez : 1/((n+b)/2) = 2/(n+b) := by field_simp
  have i := inside_gain hn hb hk
  have o := outside_gain hn hb hk
  rw [← ez] at i o
  constructor
  · apply (price_gain hn (show 0 ≤ k+1 by positivity) hz rfl i).trans
    apply le_of_eq
    unfold insidePrice
    rw [add_sub_cancel_right,add_sub_cancel_right]
    ring
  · apply (price_gain hn (show 0 ≤ k+1 by positivity) hz rfl o).trans
    apply le_of_eq
    unfold outsidePrice
    rw [show 2*((n+b)/2+(k+1)-1) = n+b+2*k by ring]
    simp only [add_sub_cancel_right]
    ring

theorem zero_skip (z h : ℚ) :
    insidePrice h 0 / z = 1/z ∧ outsidePrice h 0 z / z = 1/z := by
  simp [insidePrice,outsidePrice]

theorem positive_bonus (hn : 0 < n) (hb : 1 ≤ b) (hk : 0 ≤ k) :
    0 < bonus n b k := by
  have bp : 0 < b := by linarith
  unfold bonus
  positivity

end Screening.Split
