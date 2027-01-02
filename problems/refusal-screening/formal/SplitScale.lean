import SplitLong

/-! The exact scale, the rounded quadratic and its use in the local
comparison. Natural parameters are embedded into the rationals. -/
namespace Screening.Split
variable {t s b : ℕ}

def scale (t s : ℕ) : ℚ := (2*(target t s:ℚ)-t-1)/(2*t)

theorem factorization (ht : 3 ≤ t) (hb : b ≤ s+1) :
    (2*(value t s b:ℚ)-t-1)/(2*t) =
      ((s:ℚ)+2-b+1/t)*(((t:ℚ)-1)/2+b) := by
  have hp : 2*(value t s b:ℚ) = 2*t + 2*(b:ℚ) +
      ((s:ℚ)+2-b)*(2*t*b + (t:ℚ)*t-t) := by
    exact_mod_cast value_poly hb t
  rw [hp]
  have tp : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  field_simp
  ring

theorem baseline (ht : 3 ≤ t) (hs : 1 ≤ s) (lo : 1 ≤ b) (hi : b ≤ s+1) :
    ((s:ℚ)+2-b+1/t) ≤ scale t s / (((t:ℚ)-1)/2+b) := by
  have tq : (3:ℚ) ≤ t := by exact_mod_cast ht
  have bq : (1:ℚ) ≤ b := by exact_mod_cast lo
  have q : (value t s b:ℚ) ≤ target t s := by exact_mod_cast value_le ht hs lo hi
  rw [le_div_iff₀ (by linarith : 0 < ((t:ℚ)-1)/2+b),← factorization ht hi]
  unfold scale
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem scale_lower (ht : 3 ≤ t) (hs : t ≤ 2*s) :
    ((s:ℚ)+(t+2)/2)^2/4 < scale t s := by
  have sp : 1 ≤ s := by omega
  have io := best_range ht sp
  have p : 4*best t s + t ≤ 2*s+7 := by unfold best;omega
  have q : 2*s+4 ≤ 4*best t s + t := by unfold best;omega
  have pq : 4*(best t s:ℚ)+t ≤ 2*s+7 := by exact_mod_cast p
  have qq : 2*(s:ℚ)+4 ≤ 4*best t s+t := by exact_mod_cast q
  have tq : (3:ℚ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℚ) := by linarith
  have inv : 1/(t:ℚ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) tq
  have ip : 0 < 1/(t:ℚ) := by positivity
  let z : ℚ := ((t:ℚ)-1)/2+best t s
  let w : ℚ := (s:ℚ)+2+((t:ℚ)-1)/2+1/t
  let N : ℚ := (s:ℚ)+(t+2)/2
  have low : -1 ≤ w-2*z := by unfold w z;linarith
  have high : w-2*z ≤ 1 := by unfold w z;linarith
  have diff : (w-2*z)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  have large : N^2+1 < w^2 := by
    have a : 2 ≤ N := by unfold N; linarith
    have b : N+1/2 < w := by unfold N w;linarith
    nlinarith
  have eq : scale t s = (w-z)*z := by
    unfold scale target
    rw [factorization ht (show best t s ≤ s+1 by omega)]
    unfold w z
    ring
  rw [eq]
  change N^2/4 < _
  nlinarith

theorem strict_local {l r v d D : ℕ} (ht : 80 ≤ t) (hs : t ≤ 2*s)
    (lo : 1 ≤ b) (hi : b ≤ s+1)
    (ri : l ≤ r) (rv : l ≤ v) (rt : r < t) (vt : v < t)
    (di : t ≤ d+r) (dv : t ≤ D+v) (pos : 0 < r+v) :
    let m : ℚ := (s:ℚ)+2-b
    let Z := scale t s
    m+1/t+((r:ℚ)/d)/(2*t)+((v:ℚ)/D)/(2*t) < internalAllocation t s b l Z r v ∧
    m+1/t+((r:ℚ)/d)/(2*t)+2*(((v:ℚ)/D)/(2*t)) < exteriorAllocation t s b l Z r v := by
  have a : (t:ℚ) ≤ 2*s := by exact_mod_cast hs
  have x : (r:ℚ)+1 ≤ t := by exact_mod_cast rt
  have y : (v:ℚ)+1 ≤ t := by exact_mod_cast vt
  have u : (t:ℚ) ≤ d+r := by exact_mod_cast di
  have w : (t:ℚ) ≤ D+v := by exact_mod_cast dv
  have f : (l:ℚ)=0 ∨ 1 ≤ (l:ℚ) := by
    exact_mod_cast (by omega : l=0 ∨ 1 ≤ l)
  have t₀ : 3 ≤ t := by omega
  have h := baseline t₀ (show 1 ≤ s by omega) lo hi
  by_cases short : ((t:ℚ)-1)/2+b ≤ (13/20)*(s+((t:ℚ)+2)/2)
  · have result := large_edge (t:=t) (s:=s) (b:=b) (l:=l) (r:=r) (v:=v) (d:=d) (D:=D)
      (by exact_mod_cast ht) (by linarith) (by exact_mod_cast lo) (by exact_mod_cast hi)
      f short (scale_lower t₀ hs) (by exact_mod_cast ri) (by exact_mod_cast rv)
      (by linarith) (by linarith) (by linarith) (by linarith) (by exact_mod_cast pos)
    dsimp only
    constructor
    · exact lt_of_le_of_lt (add_le_add (add_le_add h le_rfl) le_rfl) result.1
    · exact lt_of_le_of_lt (add_le_add (add_le_add h le_rfl) le_rfl) result.2
  · exact long_edge (t:=t) (s:=s) (b:=b) (l:=l) (r:=r) (v:=v) (d:=d) (D:=D)
      (by exact_mod_cast ht) (by linarith) (by exact_mod_cast lo) f (le_of_not_ge short)
      (scale_lower t₀ hs) (by exact_mod_cast ri) (by exact_mod_cast rv)
      (by linarith) (by linarith) (by linarith) (by linarith)

end Screening.Split
