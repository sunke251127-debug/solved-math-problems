import Patterns.RatioThree
import Patterns.ThreeBitMargin

/-!
# Position, support and slope of the preferred orientation

A position specifies the two directions, pattern length, score
and word length. It leaves both splits of the length-three
pattern available. The full top degree exists even at slack zero.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Joint Ratio Filter Topology

variable {j d : ℕ} {c : Center}

def Position (j d : ℕ) (c : Center) : Prop :=
  c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=j ∧ c.n=j/2+j+3+d

def Chosen (j : ℕ) (c : Center) := Position j (best j) c

theorem exists_at (hj : 1 ≤ j) (d : ℕ) : ∃ c : Center, Position j d c :=
  ⟨⟨true,true,1,0,j/2+j+3+d,j,by decide,by omega,hj⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem shifts (hb : c.base=true) (hs : c.start=true) :
    rowShift c = 0 ∧ degreeShift c = 1 ∧ offset c = 0 ∧ boundary c = 0 := by
  simp [rowShift,degreeShift,offset,boundary,hb,hs]

theorem Position.full (h : Position j d c) : 0 < entryAt c 0 c.k := by
  obtain ⟨hp,hb,hs,hk,hn⟩ := h
  obtain ⟨hr,hu,ho,hw⟩ := shifts hb hs
  rw [← needed_iff,needed,hp,hr,hu,ho,hw,mul_one]
  split <;> omega

theorem Position.rate (h : Position j d c) (hj : j%2=1) :
    -extended c 0 = slope j d := by
  obtain ⟨hp,hb,hs,hk,hn⟩ := h
  obtain ⟨hr,hu,ho,hw⟩ := shifts hb hs
  have he : c.k+rowShift c = 2*(j/2)+1 := by omega
  have hl : c.n = offset c+(j/2+1)*c.p+(j+1)+1+d := by
    rw [hp,mul_one]
    omega
  obtain ⟨ha,hm,hc⟩ := Ratio.three c he (by omega : c.k+degreeShift c=j+1) hl
  rw [odd_scaled c he,neg_neg,ha,hm,hc,hw,Nat.cast_zero,zero_mul,hp,hk,
    coefficient d j (j/2) le_rfl (by omega : 1 ≤ j+1),with_shift (by omega)]

theorem supported (hc : 0 < entryAt c 0 c.k) :
    ∀ᶠ z : ℝ in atTop, 0 < c.row z c.k := by
  have ht : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi := ((entry_continuous c c.k).tendsto 0).comp ht
  filter_upwards [hi.eventually_const_lt hc,eventually_gt_atTop (0:ℝ)] with z he hz
  change 0 < entryAt c (1/z) c.k at he
  rw [entry_eval c (by positivity),one_div_one_div] at he
  exact pos_of_mul_pos_right he (by positivity)

theorem scaled (hc : 0 < entryAt c 0 c.k) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 (-extended c 0)) := by
  have ht : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi := ((entry_continuous c c.k).tendsto 0).comp ht
  apply ((extended_continuous c hc).tendsto.comp ht).neg.congr'
  filter_upwards [hi.eventually_const_lt hc,eventually_gt_atTop (0:ℝ)] with z he hz
  change -extended c (1/z) = _
  rw [extended_eval c (by positivity) he,one_div_one_div]
  ring

theorem Position.limit (h : Position j d c) (hj : j%2=1) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 (slope j d)) := by
  rw [← h.rate hj]
  exact scaled h.full

end Patterns.Weighted.ThreeBit
