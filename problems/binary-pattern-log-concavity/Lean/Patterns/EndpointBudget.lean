import Patterns.LowSlope

/-! A shifted comparison for inserting one tile. The companion row W has
prefix sum E B and precedes B. The marked estimate then pays for only the
difference between the slope coefficient and the marked coefficient. -/

noncomputable section
namespace Patterns.Weighted.Endpoint
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {B W X Y : Coeffs} {c d k : ℝ} {h j n : ℕ}

def Budget (B W : Coeffs) (d : ℝ) (h : ℕ) (X : Coeffs) : Prop :=
  ∀ n, (B ⊛ moment X) n ≤ (h:ℝ)*((moment B ⊛ X) n + d*(W ⊛ X) n)

theorem Budget.add (hx : Budget B W d h X) (hy : Budget B W d h Y) :
    Budget B W d h (X+Y) := by
  intro n
  simp only [moment_add, Length.add_right, Pi.add_apply]
  linarith only [hx n, hy n]

theorem Budget.scale (hx : Budget B W d h X) {a : ℝ} (ha : 0 ≤ a) :
    Budget B W d h (a • X) := by
  intro n
  simp only [moment_scale, right_scale, Pi.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx n) ha]

private theorem extend_budget (hx : Budget B W d h X) (hy : ∀ i, 0 ≤ Y i) (n : ℕ) :
    (B ⊛ Y ⊛ moment X) n ≤ (h:ℝ)*((moment B ⊛ Y ⊛ X) n+d*(W ⊛ Y ⊛ X) n) := by
  have hle : ∀ i, (B ⊛ moment X) i ≤
      ((h:ℝ) • ((moment B ⊛ X)+d • (W ⊛ X))) i := hx
  have ht := right_mono hle hy n
  rw [right_scale,Length.add_right,right_scale,Length.swap Y B,
    Length.swap Y (moment B),Length.swap Y W] at ht
  exact ht

theorem Budget.product (hx : Budget B W d h X) (hy : Budget B W d j Y)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) :
    Budget B W d (h+j) (X ⊛ Y) := by
  intro n
  have ha := extend_budget hx hY n
  rw [Length.comm Y X,Length.comm Y (moment X)] at ha
  rw [moment_product,Length.add_right,Pi.add_apply,Nat.cast_add]
  linarith only [ha,extend_budget hy hX n]

private theorem average (hx : Precedes (moment X) (c • X + unitPart ⊛ X))
    (hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    moment X n * (c*(B ⊛ X) n+(unitPart ⊛ B ⊛ X) n) ≤
      (B ⊛ moment X) n * (c*X n+(unitPart ⊛ X) n) := by
  let K := c • X + unitPart ⊛ X
  have hh : moment X n * (B ⊛ K) n ≤ (B ⊛ moment X) n * K n := by
    simp only [convolve,mul_sum,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm,mul_assoc (B i)]
    exact mul_le_mul_of_nonneg_left (hx (n-i) n (Nat.sub_le _ _)) (hB i)
  unfold K at hh
  rw [Length.add_right,right_scale,Length.swap B unitPart] at hh
  exact hh

private theorem algebra (s a b r t u v w : ℝ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hc : d < c) (hk : 0 < k)
    (hw : w*t ≤ u*b) (hm : v ≤ s*(u+d*w)) (he : v ≤ s*k*u)
    (hh : (u+v)*a*(c*b+t) ≤ v*(c*a+r)*b) :
    (c-d)*a*b ≤ k*(s*r*b-(s+1)*a*t) := by
  have hp : 0 < v := by
    rcases hv.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul,add_zero] at hh
      have hc' := hd.trans_lt hc
      exact False.elim ((show 0 < u*a*(c*b+t) by positivity).not_ge hh)
    exact e
  have hm' : v*(s*r*b-(s+1)*a*t) ≥ s*(c-d)*u*a*b := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ t*a by positivity),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ s*d*a by positivity),
      mul_le_mul_of_nonneg_right hh hs.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hm' hk.le,
    mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) ha.le) hb.le)]

/-- The slot count is h. Both comparisons are coefficientwise, with
the second guarding the degree of the delay polynomial. -/
theorem Budget.insert (hm : Budget B W d h X) (hX : Kernel X) (hB : ∀ i, 0 ≤ B i)
    (hs : 1 ≤ h) (hd : 0 ≤ d) (hc : d < c) (hk : 0 < k)
    (hx : Precedes (moment X) (c • X + unitPart ⊛ X))
    (hw : Precedes W B) (hl : unitPart ⊛ W = moment B)
    (ha : 0 < X n) (hb : 0 < (B ⊛ X) n) (hu : 0 < (moment B ⊛ X) n)
    (he : (B ⊛ moment X) n ≤ (h:ℝ)*k*(moment B ⊛ X) n) :
    (c-d)/k ≤ available h X n - available (h+1) (B ⊛ X) n := by
  have ho := prefix_average (hw.product hX) n
  rw [← Length.assoc unitPart W X,hl] at ho
  have hh := average hx hB n
  have eq : moment X n * (B ⊛ X) n = moment (B ⊛ X) n * X n := by
    unfold moment
    ring
  rw [moment_product, Pi.add_apply] at eq
  have hn : ∀ i, 0 ≤ moment X i := fun i => mul_nonneg (Nat.cast_nonneg _) (hX.nn i)
  have ht := convolve_nn unit_kernel.nn (convolve_nn hB hX.nn) n
  have hv := convolve_nn hB hn n
  have av := algebra _ _ _ ((unitPart ⊛ X) n) _ _ _ _
    (show (0:ℝ) < h by exact_mod_cast hs) ha hb ht hu hv hd hc hk ho (hm n) he
  have hh' := mul_le_mul_of_nonneg_right hh hb.le
  have eq' := congrArg (fun x => x*(c*(B ⊛ X) n+(unitPart ⊛ B ⊛ X) n)) eq
  specialize av (by linarith only [hh',eq'])
  rw [available,available,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [av]

end Patterns.Weighted.Endpoint
