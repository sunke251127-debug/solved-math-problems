import CrossIrrational
import PositiveOrder

/-! Away from the two crossings a single positive evaluation
determines every coefficient. At the fixed irrational point the
common value itself grows by an exact geometric factor. -/
namespace Hex.Honey.Charge
variable {R : Type} [CommRing R]

def eigen (z : R) := 4*(1+z)*(z^4+8*z^3+21*z^2+20*z+8)

theorem seed_error (z : R) :
    stride (seed 0 z) z=
      ⟨eigen z*(seed 0 z).a-8*(1+z)^2*quintic z,eigen z*(seed 0 z).b⟩ := by
  norm_num [stride,seed,eigen,quintic]
  constructor <;> ring

theorem after_root {z : R} (e : quintic z=0) (n : ℕ) :
    after 0 z n=⟨eigen z^n*(seed 0 z).a,eigen z^n*(seed 0 z).b⟩ := by
  induction n with
  | zero => simp [after]
  | succ n ih =>
    rw [after,ih,pow_succ]
    have h := stride_mix (eigen z^n) 0 (seed 0 z) (seed 0 z) z
    rw [seed_error,e] at h
    simp only [combine,mul_zero,zero_mul,sub_zero,add_zero,← mul_assoc] at h
    exact h

theorem special_value {z : R} (e : quintic z=0) (n : ℕ) :
    moved n 0 z=eigen z^n*moved 0 0 z := by
  rw [moved,after_root e,moved,after,travel,travel]
  have g := wide_mix (eigen z^n) 0 (seed 0 z) (seed 0 z) z
  have y := finish_mix (eigen z^n) 0 (wideStride (seed 0 z) z) (wideStride (seed 0 z) z) z
  simp only [combine,zero_mul,add_zero] at g y
  rw [g,y]

end Hex.Honey.Charge

namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {k n i j : ℕ} {A B : Finset Pt}


theorem rational_signature (p : 0<n) (a : JointOptimal A (4*n+4))
    (b : JointOptimal B (4*n+4)) {z : ℚ} (q : 0<z) (u : z≠1) :
    forcingSum A z=forcingSum B z ↔ frequency A=frequency B := by
  have x : (0:ℝ)<z := by exact_mod_cast q
  have y : (z:ℝ)≠1 := by exact_mod_cast u
  have c : (z:ℝ)≠Charge.cross := fun e => cross_irrational ⟨z,e⟩
  have f := two_crossings p a b x
  rw [or_iff_left (not_or.mpr ⟨c,y⟩)] at f
  erw [← f,← map_forcingSum A z (Rat.castHom ℝ),← map_forcingSum B z (Rat.castHom ℝ)]
  exact (Rat.cast_injective (α:=ℝ)).eq_iff.symm

theorem common_value (p : 0<n) (a : JointOptimal A (4*n+4)) :
    forcingSum A Charge.cross=
      Charge.cross^(4*n+4)*eigen Charge.cross^(n-1)*Charge.moved 0 0 Charge.cross := by
  obtain ⟨B,b,f⟩ := example_at p (Nat.zero_le (n/2))
  rw [(two_crossings p a b cross_ok.1).mpr (Or.inr (Or.inl rfl)),
    sum_at_pattern p b (Nat.zero_le _) f,Nat.sub_zero,special_value cross_ok.2,mul_assoc]

end Hex.Honey
