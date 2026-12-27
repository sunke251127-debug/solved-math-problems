import Patterns.RayLiteral

/-!
# Leading slopes of the four orientations

The sign convention here makes the reference slope negative.
The magnitude at fixed pattern p and odd score k is 4/((k+2)p²)
for the descending pair. It strictly decreases in either index.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint

variable {P p j k : ℕ}

def rate (p k : ℕ) : ℝ := 4/(((k:ℝ)+2)*(p:ℝ)^2)

theorem rate_pos (hp : 1 ≤ p) (k : ℕ) : 0 < rate p k := by
  have : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold rate
  positivity

theorem rate_lt (hP : 1 ≤ P) (hp : P ≤ p) (hk : j ≤ k)
    (hne : p ≠ P ∨ k ≠ j) : rate p k < rate P j := by
  have h : 0 < (P:ℝ) := by exact_mod_cast hP
  unfold rate
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  rcases hne with hl|hl
  · have hi : (P:ℝ) < p := by exact_mod_cast (lt_of_le_of_ne hp (Ne.symm hl))
    have he : ((j:ℝ)+2)*(P:ℝ)^2 < ((j:ℝ)+2)*(p:ℝ)^2 := by gcongr
    exact he.trans_le (by gcongr)
  have hi : (j:ℝ) < k := by exact_mod_cast (lt_of_le_of_ne hk (Ne.symm hl))
  have he : ((j:ℝ)+2)*(P:ℝ)^2 < ((k:ℝ)+2)*(P:ℝ)^2 := by gcongr
  exact he.trans_le (by gcongr)

variable (c : Center)

theorem even_origin (he : (c.k+rowShift c)%2 = 0) :
    (compactGap c).val 0 0 = 0 := by
  rw [gap_value c (entry_positive c _).ne']
  simp [factor,he]

theorem odd_origin (ho : (c.k+rowShift c)%2 = 1) :
    (compactGap c).val 0 0 =
      -(pref c / lead c.p (boundary c) (c.k+rowShift c)^2) := by
  have hk := c.hk
  have he : entryAt c 0 0 (c.k-1) = 1 := by
    rw [entry_origin,lead,if_pos (by omega)]
  have he' : entryAt c 0 0 (c.k+1) = 1 := by
    rw [entry_origin,lead,if_pos (by omega)]
  have hf : factor c 0 = 1 := if_neg (by omega)
  rw [gap_value c (entry_positive c _).ne',hf,he,he',entry_origin]
  ring

theorem lead_odd {r : ℕ} (ho : r%2 = 1) (p b : ℕ) :
    lead p b r = ((r:ℝ)+1)*p/2+b := by
  have ht : (r:ℝ) = 2*↑(r/2:ℕ)+1 := by exact_mod_cast (by omega : r = 2*(r/2)+1)
  rw [lead,if_neg (by omega)]
  linarith only [congrArg (fun x : ℝ => x*p) ht]

theorem iv_origin (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1) :
    (compactGap c).val 0 0 = -rate c.p c.k := by
  have hr : rowShift c = 0 := by simp [rowShift,hb,hs]
  have hd : degreeShift c = 1 := by simp [degreeShift,hb,hs]
  have he : boundary c = 0 := by simp [boundary,hb,hs]
  have ht : 0 < (c.p:ℝ) := by exact_mod_cast c.hp
  rw [odd_origin c (by simpa [hr] using ho),he,hr,Nat.add_zero,lead_odd ho,pref,hd,rate]
  push_cast
  field_simp <;> ring

end Patterns.Weighted.Ray
