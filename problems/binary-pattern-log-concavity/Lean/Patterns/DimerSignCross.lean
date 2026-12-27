import Patterns.DimerSignGap

/-!
# Complete crossing criterion for three-bit patterns

Both the sign and the derivative refer to the determinant of
the literal counts. Strict growth of the loss starts at zero
loss, including the root itself.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis Filter Set Topology

variable {c : Center} {b : ℕ} {z Z : ℝ}

def Crossing (c : Center) (Z : ℝ) : Prop :=
  0 < Z ∧ wordDet c Z = 0 ∧
  (∃ d : ℝ, d < 0 ∧ HasDerivAt (wordDet c) d Z) ∧
  (∀ z : ℝ, 0 < z → z < Z → 0 < wordDet c z) ∧
  (∀ z : ℝ, Z < z → wordDet c z < 0) ∧
  StrictMonoOn (Excess.loss c) (Ici Z)

theorem word_crossing (hp : c.p=1) (hm : 3 ≤ Excess.excess c)
    (hr : Excess.R c c.k=2*b+1) :
    ∃ Z : ℝ, Crossing c Z := by
  let p := frame c hm
  have h : p.r=2*b+1 := hr
  obtain ⟨Z,hZ,he⟩ := Frame.root h
  obtain ⟨d,hd,hu⟩ := Frame.simple h hZ he
  refine ⟨Z,hZ,(word_det_eq hp hZ hm).trans (Frame.at_root hZ he),
    ⟨d,hd,hu.congr_of_eventuallyEq ?_⟩,?_,?_,?_⟩
  · filter_upwards [Ioi_mem_nhds hZ] with x hx
    exact word_det_eq hp hx hm
  · intro z hz hl
    rw [word_det_eq hp hz hm]
    exact Frame.before h he hz hl
  · intro z hl
    rw [word_det_eq hp (hZ.trans hl) hm]
    exact Frame.after h he hZ hl
  intro x hx y hy hxy
  rw [Excess.loss,Excess.loss,literal_gap hp (hZ.trans_le hx) hm,
    literal_gap hp (hZ.trans_le hy) hm]
  exact Frame.increasing h hZ he hx hy hxy

theorem Crossing.unique (h : Crossing c Z) (hz : 0 < z) :
    wordDet c z = 0 ↔ z=Z := by
  refine ⟨fun h₀ => ?_,fun he => he.symm ▸ h.2.1⟩
  rcases lt_trichotomy z Z with hl|hl|hl
  · exact ((h.2.2.2.1 _ hz hl).ne' h₀).elim
  · exact hl
  exact ((h.2.2.2.2.1 _ hl).ne h₀).elim

theorem crossing_iff (hp : c.p=1) (hc : ∀ z : ℝ, 0 < z → 0 < c.row z c.k) :
    (∃ z : ℝ, 0 < z ∧ wordDet c z=0) ↔
    Excess.R c c.k%2=1 ∧ 3 ≤ Excess.excess c := by
  constructor
  · rintro ⟨z,hz,he⟩
    constructor
    · by_contra hn
      have h : Excess.R c c.k=2*(Excess.R c c.k/2) := by omega
      exact (delta_even hp hz h (hc _ hz)).ne' he
    exact le_of_not_gt fun hn => (delta_short hp hz hn (hc _ hz)).ne' he
  rintro ⟨hr,hm⟩
  obtain ⟨Z,h⟩ := word_crossing hp hm (b:=Excess.R c c.k/2) (by omega)
  exact ⟨Z,h.1,h.2.1⟩

theorem rate_lub (hp : c.p=1) (hm : 3 ≤ Excess.excess c)
    (hr : Excess.R c c.k=2*b+1) :
    IsLUB (Excess.loss c '' Ioi 0) ((frame c hm).topRate b) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact (odd_rate hp hz hm hr).le
  intro y hy
  exact le_of_tendsto (exact_limit hp hm hr)
    ((eventually_gt_atTop (0:ℝ)).mono (fun z hz => hy ⟨z,hz,rfl⟩))

end Patterns.Weighted.DimerSign
