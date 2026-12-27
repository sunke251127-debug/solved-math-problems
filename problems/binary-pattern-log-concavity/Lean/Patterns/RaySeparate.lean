import Patterns.RayRates

/-!
# Every noncritical column separates at reciprocal activity zero

For the three orientations of degree shift zero the row index r
can exceed the score. An odd r is still at least the first retained
odd score. The strict margin follows from r(r+2) < (r+1)².
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint

variable {P K p r k j b : ℕ}

theorem ordinary (hp : 1 ≤ P) (hl : P ≤ p) (hr : k ≤ r) (hj : j ≤ r) (ho : r%2 = 1)
    (b : ℕ) : (k:ℝ)/lead p b r ^ 2 < rate P j := by
  have h : 0 < (P:ℝ) := by exact_mod_cast hp
  have he : ((r:ℝ)+1)*P/2 ≤ lead p b r := by
    rw [lead_odd ho]
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    gcongr
  have hs : (k:ℝ)*((j:ℝ)+2) < ((r:ℝ)+1)^2 := by
    calc
      _ ≤ (r:ℝ)*(r+2) := by gcongr
      _ < _ := by linarith
  rw [rate,div_lt_div_iff₀ (sq_pos_of_pos (lead_pos (hp.trans hl) _ _)) (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) he 2,
    mul_lt_mul_of_pos_right hs (sq_pos_of_pos h)]

def Main (P K : ℕ) (c : Center) : Prop :=
  c.base = true ∧ c.start = true ∧ c.p = P ∧ c.k = firstOddAtLeast K

variable {c : Center}

theorem separate (hp : 1 ≤ P) (hc : c.fits P K) (hx : ¬Main P K c) :
    -rate P (firstOddAtLeast K) < (compactGap c).val 0 0 := by
  rcases (show (c.k+rowShift c)%2=0 ∨ (c.k+rowShift c)%2=1 by omega) with he|ho
  · rw [even_origin c he]
    exact neg_neg_of_pos (rate_pos hp _)
  by_cases h : c.base = true ∧ c.start = true
  · have h₀ : rowShift c = 0 := by simp [rowShift,h.1,h.2]
    rw [h₀,Nat.add_zero] at ho
    have he : c.p ≠ P ∨ c.k ≠ firstOddAtLeast K := by
      by_contra! hh
      exact hx ⟨h.1,h.2,hh.1,hh.2⟩
    rw [iv_origin c h.1 h.2 ho]
    exact neg_lt_neg (rate_lt hp hc.1 (firstOddAtLeast_le_of_odd hc.2 ho) he)
  have hd : degreeShift c = 0 := by
    cases hb : c.base <;> cases hs : c.start <;> simp [hb,hs,degreeShift] at h ⊢
  have he : pref c = (c.k:ℝ) := by
    rw [pref,hd,Nat.cast_zero,add_zero]
    field_simp
  rw [odd_origin c ho,he]
  exact neg_lt_neg (ordinary hp hc.1 (Nat.le_add_right _ _)
    (firstOddAtLeast_le_of_odd (hc.2.trans (Nat.le_add_right _ _)) ho) ho _)

def target (P K : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) : Center :=
  ⟨true,true,P,0,1,firstOddAtLeast K,hp,le_rfl,firstOddAtLeast_pos K hk⟩

theorem target_main (hp : 1 ≤ P) (hk : 1 ≤ K) : Main P K (target P K hp hk) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem main_value (h : Main P K c) :
    (compactGap c).val 0 0 = -rate P (firstOddAtLeast K) := by
  have ho : c.k%2 = 1 := by rw [h.2.2.2,firstOddAtLeast_odd]
  rw [iv_origin c h.1 h.2.1 ho,h.2.2.1,h.2.2.2]

end Patterns.Weighted.Ray
