import Patterns.DimerTilt

/-! A pair of free factors can be reused. The marked derivative
of a new factor is tested after smoothing by just this pair, and the
log-concavity of the remaining product permits the operation to repeat. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def pad (X : Coeffs) := (unitPart ⊛ unitPart) ⊛ X

structure Padded (X : Coeffs) : Prop where
  reg : Kernel X
  order : Precedes (pad (moment X)) (halfSum (pad X))

structure Room (X : Coeffs) : Prop where
  slope : Slope X
  short : ∃ Z : Coeffs, Kernel Z ∧ X=pad Z

variable {X Y : Coeffs}

theorem half_product (X Y : Coeffs) :
    halfSum X ⊛ Y=halfSum (X ⊛ Y) := by
  rw [halfSum,Length.add_left,scale_product,Length.assoc,halfSum]

theorem pad_shift (X : Coeffs) :
    markedShift 1 (pad X)=pad (moment X)+(2:ℝ) • halfSum (pad X) := by
  have hh := moment_product (parts unitPart 2) X
  rw [moment_parts,parts_two,scale_product,Length.add_left,Length.assoc unitPart (unitPart ⊛ unitPart) X,
    Nat.cast_ofNat] at hh
  funext n
  have ht := congrFun hh n
  simp only [moment,pad,markedShift,halfSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linarith only [ht]

theorem padded_iff : Padded X ↔ Kernel X ∧
    Precedes (markedShift 1 (pad X)) (halfSum (pad X)) := by
  rw [pad_shift]
  constructor
  · intro h
    refine ⟨h.reg,?_⟩
    intro i j hij
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [h.order i j hij]
  rintro ⟨hx,ho⟩
  refine ⟨hx,?_⟩
  intro i j hij
  specialize ho i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ho
  linarith only [ho]

theorem Room.reg (hx : Room X) : Kernel X := by
  obtain ⟨Z,hZ,rfl⟩ := hx.short
  exact (unit_kernel.product unit_kernel).product hZ

theorem Room.product (hx : Room X) (hy : Padded Y) : Room (X ⊛ Y) := by
  have ha := Precedes.product hx.slope hy.reg
  change Precedes (moment X ⊛ Y) (halfSum X ⊛ Y) at ha
  rw [half_product] at ha
  obtain ⟨Z,hZ,rfl⟩ := hx.short
  constructor
  · have hb := hy.order.product hZ
    rw [half_product,pad,pad,Length.assoc (unitPart ⊛ unitPart) (moment Y) Z,
      Length.assoc (unitPart ⊛ unitPart) Y Z,Length.comm (moment Y) Z,Length.comm Y Z,
      ← Length.assoc (unitPart ⊛ unitPart) Z,← Length.assoc (unitPart ⊛ unitPart) Z] at hb
    change Precedes (moment (pad Z ⊛ Y)) (halfSum (pad Z ⊛ Y))
    intro i j hij
    rw [moment_product]
    rw [Pi.add_apply,Pi.add_apply,add_mul,add_mul]
    exact add_le_add (ha i j hij) (hb i j hij)
  · exact ⟨Z ⊛ Y,hZ.product hy.reg,Length.assoc _ _ _⟩

theorem padded_of_slope (hx : Slope X) (hr : Kernel X) : Padded X := by
  refine ⟨hr,?_⟩
  have h := Precedes.product hx (unit_kernel.product unit_kernel)
  change Precedes (moment X ⊛ _) (halfSum X ⊛ _) at h
  rw [half_product,Length.comm (moment X),Length.comm X] at h
  exact h

end Patterns.Weighted.Dimer
