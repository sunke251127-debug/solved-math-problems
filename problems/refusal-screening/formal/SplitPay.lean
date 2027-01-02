import SplitLarge

/-! The large-parameter inequality. On a minimum cover every cover point
has an exterior neighbour, hence t-r ≤ d also for an internal endpoint.
The prices below are lower bounds using q ≤ K on all secondary events. -/
namespace Screening.Split

variable {t s b l Z r v d D : ℚ}

def fixedRate (t l : ℚ) :=
  if l ≤ t/3 then 1/(2*t*(2*t/3)) else 1/(2*t)

def slopeRate (t l : ℚ) :=
  if l ≤ t/3 then (3/4)/t else 1/(2*t)

theorem portion (ht : 80 ≤ t) (hl : 0 ≤ l)
    (lo : l ≤ r) (hi : r ≤ t-1) (deg : t-r ≤ d) :
    (r/d)/(2*t) ≤ l*fixedRate t l+(r-l)*slopeRate t l := by
  have tp : 0 < t := by linarith
  unfold fixedRate slopeRate
  by_cases small : l ≤ t/3
  · rw [if_pos small,if_pos small]
    have h := div_le_div_of_nonneg_right (early_exterior ht hl small lo hi deg)
        (show 0 ≤ 2*t by positivity)
    have cp : 0 < 2*t/3 := by linarith
    exact h.trans (le_of_eq (by field_simp; ring))
  · rw [if_neg small,if_neg small]
    have h : r/d ≤ r := by
      rw [div_le_iff₀ (by linarith : 0 < d)]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ d by linarith) (hl.trans lo)]
    exact (div_le_div_of_nonneg_right h (show 0 ≤ 2*t by positivity)).trans
      (le_of_eq (by ring))

theorem rate_comparison (ht : 80 ≤ t) (hs : t/2 ≤ s)
    (bp : 1 ≤ b) (bt : b ≤ s+1) (hl : 0 ≤ l)
    (lt : l ≤ t-1) (short : (t-1)/2+b ≤ (13/20)*(s+(t+2)/2))
    (hz : (s+(t+2)/2)^2/4 < Z) :
    0 < fixedRate t l ∧ 3*fixedRate t l < step t l ∧
      slopeRate t l < priceI t s b l Z ∧ 2*slopeRate t l < priceX t s b l Z := by
  have tp : 0 < t := by linarith
  have rates₀ := rates ht hs bp bt hl lt short hz
  unfold fixedRate step slopeRate
  by_cases early : l ≤ t/3
  · rw [if_pos early,if_pos early,if_pos early]
    have h : 0 < 2*t/3 := by linarith
    obtain ⟨i,x⟩ := rates₀.2 early
    refine ⟨by positivity,?_,lt_of_le_of_lt ?_ i,lt_of_le_of_lt ?_ x⟩
    · simpa only [mul_one_div] using early_room ht
    · rw [div_le_div_iff₀ tp (by norm_num : (0:ℚ)<60)]
      linarith
    · rw [← mul_div_assoc,div_le_div_iff₀ tp (by norm_num : (0:ℚ)<50)]
      linarith
  · rw [if_neg early,if_neg early,if_neg early]
    obtain ⟨i,x⟩ := rates₀.1
    have pos : 0 < 2*t := by positivity
    refine ⟨by positivity,?_,lt_of_le_of_lt ?_ i,lt_of_le_of_lt ?_ x⟩
    · rw [mul_one_div,div_lt_div_iff₀ pos (by norm_num : (0:ℚ)<53)]
      linarith
    · rw [div_le_div_iff₀ pos (by norm_num : (0:ℚ)<92)]
      linarith
    · rw [mul_one_div,div_le_div_iff₀ pos (by norm_num : (0:ℚ)<80)]
      linarith

def internalAllocation (t s b l Z r v : ℚ) :=
  Z*(insidePrice (t+b) l / ((t-1)/2+b+l))+
    (r-l)*priceI t s b l Z+(v-l)*priceI t s b l Z

def exteriorAllocation (t s b l Z r v : ℚ) :=
  Z*(outsidePrice (t+b) l ((t-1)/2+b+l) / ((t-1)/2+b+l))+
    (r-l)*priceI t s b l Z+(v-l)*priceX t s b l Z

theorem large_edge (ht : 80 ≤ t) (hs : t/2 ≤ s) (bp : 1 ≤ b)
    (bt : b ≤ s+1) (hl : l=0 ∨ 1 ≤ l)
    (short : (t-1)/2+b ≤ (13/20)*(s+(t+2)/2)) (hz : (s+(t+2)/2)^2/4 < Z)
    (ri : l ≤ r) (rv : l ≤ v) (hi : r ≤ t-1) (hv : v ≤ t-1)
    (di : t-r ≤ d) (dv : t-v ≤ D) (pos : 0 < r+v) :
    Z/((t-1)/2+b)+(r/d)/(2*t)+(v/D)/(2*t) < internalAllocation t s b l Z r v ∧
    Z/((t-1)/2+b)+(r/d)/(2*t)+2*((v/D)/(2*t)) < exteriorAllocation t s b l Z r v := by
  have lp : 0 ≤ l := by rcases hl with h|h <;> linarith
  have lt := ri.trans hi
  have x₀ := portion ht lp ri hi di
  have y₀ := portion ht lp rv hv dv
  have y₁ : 2*((v/D)/(2*t)) ≤ l*(2*fixedRate t l)+(v-l)*(2*slopeRate t l) := by
    nlinarith
  obtain ⟨i,x⟩ := primary_room ht hs bp bt hl lt short hz
  obtain ⟨f,room,iq,xq⟩ := rate_comparison ht hs bp bt lp lt short hz
  have a := collect lp ri rv pos x₀ y₀ (show _ < step t l by linarith) iq iq
  have b' := collect lp ri rv pos x₀ y₁ (show _ < step t l by linarith) iq xq
  unfold internalAllocation exteriorAllocation
  constructor <;> linarith

end Screening.Split
