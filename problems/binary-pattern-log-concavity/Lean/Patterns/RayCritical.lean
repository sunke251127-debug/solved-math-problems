import Patterns.RayExpansion
import Patterns.RayRates

/-!
# The descending pair at the origin

Both neighbors use an even number of cells. Divide the intervening
odd row by its leading mass to obtain the plain average of p terms.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Joint Axis Filter Topology Second

variable (c : Center) {n : ℕ}

def baseCost := c.k/2*c.p

theorem iv_entries (hb : c.base = true) (hs : c.start = true)
    (ho : c.k%2 = 1) (n : ℕ) :
    entryAt c 0 (1/n) (c.k-1) = factorAt (baseCost c) c.k n ∧
    entryAt c 0 (1/n) c.k =
      lead c.p 0 c.k * average c.p (baseCost c) (c.k+1) n ∧
    entryAt c 0 (1/n) (c.k+1) = factorAt (baseCost c+c.p) (c.k+2) n := by
  have hk := c.hk
  have hp : 0 < (c.p:ℝ) := by exact_mod_cast c.hp
  have h₁ := even_value (1/(n:ℝ)) c.p 0 c.k (c.k/2) 0
  have h₂ := odd_value (1/(n:ℝ)) c.p 0 (c.k+1) (c.k/2) 0
  have h₃ := even_value (1/(n:ℝ)) c.p 0 (c.k+2) (c.k/2+1) 0
  rw [show 2*(c.k/2) = c.k-1 by omega] at h₁
  rw [show 2*(c.k/2)+1 = c.k by omega] at h₂
  rw [show 2*(c.k/2+1) = c.k+1 by omega,Nat.succ_mul] at h₃
  simp only [Nat.zero_add,Nat.cast_zero,zero_mul,add_zero] at h₁ h₂ h₃
  have hd : degreeShift c = 1 := by simp [degreeShift,hb,hs]
  have hr : rowShift c = 0 := by simp [rowShift,hb,hs]
  have he : boundary c = 0 := by simp [boundary,hb,hs]
  have ha : offset c = 0 := by simp [offset,hb,hs]
  simp only [entryAt,entryForm,hr,hd,he,ha,Nat.add_zero,show c.k-1+1 = c.k by omega]
  refine ⟨h₁,?_,h₃⟩
  rw [h₂,lead,if_neg (by omega),Nat.cast_zero,add_zero,average]
  unfold factorAt baseCost
  field_simp

theorem iv_rate (hb : c.base = true) (hs : c.start = true)
    (ho : c.k%2 = 1) : pref c / lead c.p 0 c.k ^ 2 = rate c.p c.k := by
  have hr : rowShift c = 0 := by simp [rowShift,hb,hs]
  have he : boundary c = 0 := by simp [boundary,hb,hs]
  have ht := odd_origin c (by simpa [hr] using ho)
  rw [iv_origin c hb hs ho,he,hr,Nat.add_zero] at ht
  exact neg_injective ht.symm

theorem iv_scaled (hb : c.base = true) (hs : c.start = true)
    (ho : c.k%2 = 1) (h : entryAt c 0 (1/n) c.k ≠ 0) :
    (compactGap c).val 0 (1/n) = -rate c.p c.k * ratioAt c.p (baseCost c) c.k n := by
  have hr : rowShift c = 0 := by simp [rowShift,hb,hs]
  have hf : factor c 0 = 1 := by rw [factor,hr,Nat.add_zero,if_neg (by omega)]
  obtain ⟨h₁,h₂,h₃⟩ := iv_entries c hb hs ho n
  rw [gap_value c h,h₁,h₂,h₃,hf,← iv_rate c hb hs ho,ratioAt,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem iv_exp (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1) :
    Expands (fun n : ℕ => (compactGap c).val 0 (1/n))
      (-rate c.p c.k) (-rate c.p c.k*((c.p:ℝ)-c.k))
      (-rate c.p c.k*quad c.k (baseCost c) c.p) := by
  have he := (ratio_exp c.hp (baseCost c) c.k).smul (-rate c.p c.k)
  rw [mul_one] at he
  apply he.congr
  have hh := (entry_joint c c.k).comp (constant_weight 0)
  filter_upwards [hh.eventually_ne (entry_positive c _).ne'] with n hn
  exact (iv_scaled c hb hs ho hn).symm

end Patterns.Weighted.Ray
