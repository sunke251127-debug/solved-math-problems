import Patterns.DimerLayer

/-! Interpolation on the spectral interval [0,4]. The two-slot
path itself uses only [0,1]. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {p h : ℕ} {us : List Grid.Corner} {X : Coeffs} {b z : ℝ}

def Interval (z : ℝ) := 0 ≤ z ∧ z ≤ 4

theorem two_plain {k : ℤ} (hk : 0 < k) (hz : 0 ≤ z) (hz' : z ≤ (k:ℝ)) :
    Cone p 2 2 (Grid.two 0 k) (pair p z) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hu : Cone p 2 2 (Grid.two 0 k) (corner p 2 2 ⟨0,0,0,0⟩) :=
    Cone.base (by simp [Grid.two]) le_rfl le_rfl le_rfl le_rfl
  have hv : Cone p 2 2 (Grid.two 0 k) (corner p 2 2 ⟨0,k,0,0⟩) :=
    Cone.base (by simp [Grid.two]) le_rfl hk.le le_rfl le_rfl
  have ht := (hu.scale (sub_nonneg.mpr ((div_le_one hp).mpr hz'))).add
    (hv.scale (div_nonneg hz hp.le))
  convert ht using 1
  funext i
  rw [pair_block]
  simp only [corner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_zero]
  field_simp
  ring

theorem two_edge (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Cone p 2 2 (Grid.two 1 1) (raised p z) := by
  have hu : Cone p 2 2 (Grid.two 1 1) (corner p 2 2 ⟨1,0,0,0⟩) :=
    Cone.base (by simp [Grid.two]) (by decide) le_rfl le_rfl le_rfl
  have hv : Cone p 2 2 (Grid.two 1 1) (corner p 2 2 ⟨1,1,0,0⟩) :=
    Cone.base (by simp [Grid.two]) (by decide) (by decide) le_rfl le_rfl
  convert (hu.scale (sub_nonneg.mpr hz')).add (hv.scale hz) using 1
  funext i
  rw [raised_block]
  norm_num [corner]
  ring

def LinearOn (F : ℝ → Coeffs) :=
  ∀ z : ℝ, F z=(1-z/4) • F 0+(z/4) • F 4

theorem linear_pair (p : ℕ) : LinearOn (pair p) := by
  intro z
  funext i
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem linear_raised (p : ℕ) : LinearOn (raised p) := by
  intro z
  funext i
  simp only [raised,pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Lifted.interpolate {F : ℝ → Coeffs} (hf : LinearOn F) (hz : Interval z)
    (hu : Lifted p h us (X ⊛ F 0)) (hv : Lifted p h us (X ⊛ F 4)) :
    Lifted p h us (X ⊛ F z) := by
  rw [hf,Length.add_right,right_scale,right_scale]
  exact (hu.scale (by linarith only [hz.2])).add (hv.scale (by linarith only [hz.1]))

theorem Lifted.bilinear {F G : ℝ → Coeffs} (hf : LinearOn F) (hg : LinearOn G)
    (hb : Interval b) (hz : Interval z)
    (ha : Lifted p h us (F 0 ⊛ G 0)) (hc : Lifted p h us (F 0 ⊛ G 4))
    (hd : Lifted p h us (F 4 ⊛ G 0)) (he : Lifted p h us (F 4 ⊛ G 4)) :
    Lifted p h us (F b ⊛ G z) := by
  rw [hf,Length.add_left,scale_product,scale_product]
  exact ((interpolate hg hz ha hc).scale (by linarith only [hb.2])).add
    ((interpolate hg hz hd he).scale (by linarith only [hb.1]))

end Patterns.Weighted.Dimer
