import SplitPay

/-! Long witnesses are already paid for by the quadratic gap. We use
no bonus on these edges. -/
namespace Screening.Split
variable {t s b l Z r v d D : ℚ}

theorem bare_price (ht : 3 ≤ t) (bp : 1 ≤ b) (hl : l = 0 ∨ 1 ≤ l)
    (zp : 0 ≤ Z) :
    let z := (t-1)/2+b
    Z/z ≤ Z*(insidePrice (t+b) l / (z+l)) ∧
    Z/z ≤ Z*(outsidePrice (t+b) l (z+l) / (z+l)) := by
  dsimp only
  rcases hl with rfl|hl
  · simp [insidePrice,outsidePrice,div_eq_mul_inv]
  let n := t+b-1
  let z := (t-1)/2+b
  have np : 0 < n := by unfold n; linarith
  have h := both_gains np bp (show 0 ≤ l-1 by linarith)
  dsimp only at h
  rw [show (n+b)/2 = z by unfold n z;ring,show n+1=t+b by unfold n;ring,
    sub_add_cancel] at h
  have z0 : 0 < z := by unfold z;linarith
  have lp : 0 < l := by linarith
  have hi : 0 ≤ l-1 := by linarith
  have bp' : 0 < b := by linarith
  have q : 1/z ≤ 1/z+l/((z+l)*n)*bonus n b (l-1) := by
    unfold bonus
    exact le_add_of_nonneg_right (by positivity)
  rw [div_eq_mul_one_div Z]
  exact ⟨mul_le_mul_of_nonneg_left (q.trans h.1) zp,
         mul_le_mul_of_nonneg_left (q.trans h.2) zp⟩

theorem bare_alloc (ht : 3 ≤ t) (sp : 0 ≤ s) (bp : 1 ≤ b)
    (hl : l=0 ∨ 1 ≤ l) (zp : 0 ≤ Z) (ri : l ≤ r) (rv : l ≤ v) :
    Z/((t-1)/2+b) ≤ internalAllocation t s b l Z r v ∧
    Z/((t-1)/2+b) ≤ exteriorAllocation t s b l Z r v := by
  obtain ⟨p,q⟩ := bare_price ht bp hl zp
  have lp : 0 ≤ l := by rcases hl with h|h <;> linarith
  have ip : 0 ≤ priceI t s b l Z :=
    div_nonneg zp (mul_nonneg (by linarith) (by linarith))
  have xp : 0 ≤ priceX t s b l Z :=
    div_nonneg zp (mul_nonneg (by linarith) (by linarith))
  have a := mul_nonneg (sub_nonneg.mpr ri) ip
  have c := mul_nonneg (sub_nonneg.mpr rv) ip
  have d := mul_nonneg (sub_nonneg.mpr rv) xp
  unfold internalAllocation exteriorAllocation
  constructor <;> linarith

theorem long_room {N z : ℚ} (hp : 80 ≤ N) (big : 13/20*N ≤ z)
    (hz : N^2/4 < Z) : N+21/10-z < Z/z := by
  rw [lt_div_iff₀ (by linarith : 0 < z)]
  have p := mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ z-7/20*N-21/10 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ N-80 by linarith)]

theorem crude_cost (ht : 3 ≤ t) (ru : r ≤ t-1) (dr : t-r ≤ d) :
    (r/d)/(2*t) ≤ 1/2 := by
  rw [div_le_iff₀ (by linarith : 0 < 2*t),div_le_iff₀ (by linarith : 0 < d)]
  nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ t by linarith)]

theorem long_edge (ht : 80 ≤ t) (hs : t/2 ≤ s) (bp : 1 ≤ b)
    (hl : l=0 ∨ 1 ≤ l) (big : 13/20*(s+(t+2)/2) ≤ (t-1)/2+b)
    (hz : (s+(t+2)/2)^2/4 < Z)
    (ri : l ≤ r) (rv : l ≤ v) (hi : r ≤ t-1) (hv : v ≤ t-1)
    (di : t-r ≤ d) (dv : t-v ≤ D) :
    s+2-b+1/t+(r/d)/(2*t)+(v/D)/(2*t) < internalAllocation t s b l Z r v ∧
    s+2-b+1/t+(r/d)/(2*t)+2*((v/D)/(2*t)) < exteriorAllocation t s b l Z r v := by
  have hp : 3 ≤ t := by linarith
  have h := long_room (by linarith : 80 ≤ s+(t+2)/2) big hz
  have x := crude_cost hp hi di
  have y := crude_cost hp hv dv
  have inv : 1/t ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨p,q⟩ := bare_alloc hp (by linarith : 0 ≤ s) bp hl
      (show 0 ≤ Z by nlinarith [sq_nonneg (s+(t+2)/2)]) ri rv
  constructor <;> linarith

end Screening.Split
