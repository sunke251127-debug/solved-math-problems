import Patterns.DimerCorners

/-! The three- and four-slot products. In the asymmetric last
identity the marked term has coefficient a. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable (p : ℕ) (a b : ℤ)

theorem short_plain : step p ⊛ pair p a=corner p 3 3 ⟨0,a,0,0⟩ := by
  rw [pair_block,Length.add_right,right_scale,block_step,block_step]
  norm_num [corner]

theorem short_left : altered p ⊛ pair p a=corner p 3 3 ⟨1,a,a,0⟩ := by
  rw [altered,Length.add_left,short_plain,pair_block,Length.add_right,right_scale,
    block_outer,block_outer]
  funext i
  norm_num [corner]
  ring

theorem short_right : step p ⊛ raised p a=corner p 3 3 ⟨1,a,0,0⟩ := by
  rw [raised_block,Length.add_right,Length.add_right,right_scale,block_step,block_step,block_step]
  funext i
  norm_num [corner]
  ring

theorem long_plain :
    pair p a ⊛ pair p b=corner p 4 4 ⟨0,a+b,0,a*b⟩ := by
  rw [pair,Length.add_left,scale_product,Length.assoc,pair_block]
  simp only [Length.add_right,right_scale,block_step,block_domino]
  funext i
  norm_num [corner]
  ring

theorem long_right :
    pair p a ⊛ raised p b=corner p 4 4 ⟨1,a+b,a,a*b⟩ := by
  rw [pair,Length.add_left,scale_product,Length.assoc,raised_block]
  simp only [Length.add_right,right_scale,block_step,block_domino]
  funext i
  norm_num [corner]
  ring

theorem lift_short {z : ℝ} (hz : Interval z) :
    Lifted p 3 Grid.threePlain (step p ⊛ pair p z) := by
  apply Lifted.interpolate (linear_pair p) hz
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,short_plain]
    apply Lifted.base <;> first | decide | simp [Grid.threePlain,Grid.two]
  · rw [show (4:ℝ)=((4:ℤ):ℝ) by norm_num,short_plain]
    apply Lifted.base <;> first | decide | simp [Grid.threePlain,Grid.two]

theorem lift_left {z : ℝ} (hz : Interval z) :
    Lifted p 3 Grid.threeEdge (altered p ⊛ pair p z) := by
  apply Lifted.interpolate (linear_pair p) hz
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,short_left]
    apply Lifted.base <;> first | decide | simp [Grid.threeEdge]
  · rw [show (4:ℝ)=((4:ℤ):ℝ) by norm_num,short_left]
    apply Lifted.base <;> first | decide | simp [Grid.threeEdge]

theorem lift_right {z : ℝ} (hz : Interval z) :
    Lifted p 3 Grid.threeEdge (step p ⊛ raised p z) := by
  apply Lifted.interpolate (linear_raised p) hz
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,short_right]
    apply Lifted.base <;> first | decide | simp [Grid.threeEdge]
  · rw [show (4:ℝ)=((4:ℤ):ℝ) by norm_num,short_right]
    apply Lifted.base <;> first | decide | simp [Grid.threeEdge]

theorem lift_double {u v : ℝ} (hu : Interval u) (hv : Interval v) :
    Lifted p 4 Grid.fourPlain (pair p u ⊛ pair p v) := by
  apply Lifted.bilinear (linear_pair p) (linear_pair p) hu hv
  all_goals
    simp only [show (0:ℝ)=((0:ℤ):ℝ) by simp,show (4:ℝ)=((4:ℤ):ℝ) by norm_num,long_plain]
    apply Lifted.base <;> first | decide | norm_num [Grid.fourPlain]

theorem lift_raised {u v : ℝ} (hu : Interval u) (hv : Interval v) :
    Lifted p 4 Grid.fourEdge (pair p u ⊛ raised p v) := by
  apply Lifted.bilinear (linear_pair p) (linear_raised p) hu hv
  all_goals
    simp only [show (0:ℝ)=((0:ℤ):ℝ) by simp,show (4:ℝ)=((4:ℤ):ℝ) by norm_num,long_right]
    apply Lifted.base <;> first | decide | norm_num [Grid.fourEdge]

end Patterns.Weighted.Dimer
