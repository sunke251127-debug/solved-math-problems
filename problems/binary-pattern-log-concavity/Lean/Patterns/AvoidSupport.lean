import Patterns.AvoidTracks

/-! Every free row has a full half-line of positive coefficients
at zero weight. Only the left endpoint can change at the boundary. -/

noncomputable section
namespace Patterns.Weighted.Avoid
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

private def Starts (f : Coeffs) (a : ℕ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ n, 0 < f n ↔ a < n

private theorem one_more {f g : Coeffs} {a : ℕ} (hf : Kernel f) (h : 0 < f 1)
    (hg : Starts g a) : Starts (f ⊛ g) (a+1) := by
  refine ⟨convolve_nn hf.nn hg.1,fun n => ?_⟩
  rw [convolve_pos_iff hf.nn hg.1]
  constructor
  · rintro ⟨i,j,he,hi,hj⟩
    have := hf.start hi
    have := (hg.2 j).mp hj
    omega
  · intro hn
    exact ⟨1,n-1,by omega,h,(hg.2 _).mpr (by omega)⟩

variable (m : Model) (p : ℕ)

private theorem free_support (hp : 1 ≤ p) (hz : m.z=0) (r s : ℕ) :
    Starts (free m p r s) (r+s) := by
  induction r with
  | zero =>
    rw [zero_add]
    induction s with
    | zero =>
      rw [start]
      refine ⟨unit_kernel.nn,fun i => ?_⟩
      cases i <;> simp [unitPart]
    | succ s ih =>
      rw [← unrestricted m p hp]
      exact one_more unit_kernel (by norm_num [unitPart]) ih
  | succ r ih =>
    rw [← restricted m p hz,show r+1+s=r+s+1 by omega]
    exact one_more (capped_kernel p) (by simp [capped,hp]) ih

theorem track_support (hp : 1 ≤ p) (hz : m.z=0) (r s t : ℕ) :
    0 < track m p r s t ↔ r+s < t ∨ (0 < m.boundary ∧ 1 ≤ r ∧ r+s ≤ t) := by
  cases r with
  | zero =>
    rw [track_zero,(free_support m p hp hz 0 s).2]
    simp
  | succ r =>
    have ha := free_support m p hp hz (r+1) s
    have hb := free_support m p hp hz r s
    rw [track_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have he : r+1+s ≤ t ↔ r+s < t := by omega
    rw [he,← hb.2,← ha.2]
    have hx := ha.1 t
    have hy := hb.1 t
    have hz' := m.hb
    constructor
    · intro hh
      by_cases hu : 0 < free m p (r+1) s t
      · exact Or.inl hu
      have hv : 0 < m.boundary*free m p r s t := by linarith only [hh,hu]
      exact Or.inr ⟨pos_of_mul_pos_left hv hy,by omega,pos_of_mul_pos_right hv hz'⟩
    · rintro (ht|⟨ht,_,hv⟩)
      · exact add_pos_of_pos_of_nonneg ht (mul_nonneg hz' hy)
      · exact add_pos_of_nonneg_of_pos hx (mul_pos ht hv)

end Patterns.Weighted.Avoid
