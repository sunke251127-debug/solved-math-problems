import Patterns.LengthSeries

/-! Likelihood-ratio order of coefficient rows. All statements use
cross products, allowing zero entries at both ends of the support. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def Precedes (f g : Coeffs) : Prop :=
  ∀ i j, i ≤ j → f j * g i ≤ f i * g j

/-- Nonnegative, supported on positive lengths, with all order-two
Toeplitz minors nonnegative. -/
structure Kernel (f : Coeffs) : Prop where
  zero : f 0=0
  nn : ∀ i, 0 ≤ f i
  cross : ∀ i j d, i ≤ j → f i * f (j+d) ≤ f (i+d) * f j

variable {f g h : Coeffs}

theorem Kernel.between (hf : Kernel f) {a b i : ℕ}
    (ha : 0 < f a) (hb : 0 < f b) (hl : a ≤ i) (hu : i ≤ b) : 0 < f i := by
  have hc := hf.cross a i (b-i) hl
  rw [Nat.add_sub_of_le hu] at hc
  exact pos_of_mul_pos_right ((mul_pos ha hb).trans_le hc) (hf.nn _)

theorem Kernel.translate (hf : Kernel f) {a b i j : ℕ} (hab : a ≤ b) (hij : i ≤ j) :
    f (i-b)*f (j-a) ≤ f (i-a)*f (j-b) := by
  by_cases ht : b ≤ i
  · have h := hf.cross (i-b) (j-b) (b-a) (by omega)
    rwa [show j-b+(b-a)=j-a by omega,show i-b+(b-a)=i-a by omega] at h
  · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ b),hf.zero,zero_mul]
    exact mul_nonneg (hf.nn _) (hf.nn _)

private theorem extend (f g : Coeffs) (hg : g 0=0) (i j : ℕ) (h : i ≤ j) :
    (f ⊛ g) i = ∑ a ∈ range (j+1), f a*g (i-a) := by
  apply sum_subset (range_mono (by omega : i+1 ≤ j+1))
  intro a _ ha
  have hn := not_lt.mp (mt mem_range.mpr ha)
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ a),hg,mul_zero]


private def pairSum (f g h : Coeffs) (i j a b : ℕ) :=
  (f a*g b - f b*g a)*(h (i-a)*h (j-b) - h (i-b)*h (j-a))

private theorem sum_formula (f g h : Coeffs) (hh : Kernel h) {i j : ℕ} (hij : i ≤ j) :
    (∑ a ∈ range (j+1), ∑ b ∈ range (j+1), pairSum f g h i j a b) =
      2*((f ⊛ h) i*(g ⊛ h) j - (f ⊛ h) j*(g ⊛ h) i) := by
  let T (a b : ℕ) := f a*h (i-a)*(g b*h (j-b))-f a*h (j-a)*(g b*h (i-b))
  have he (a b : ℕ) : pairSum f g h i j a b = T a b + T b a := by
    unfold pairSum T
    ring
  simp only [he,sum_add_distrib]
  rw [sum_comm (f := fun a b => T b a),← two_mul]
  rw [extend f _ hh.zero i j hij,extend g _ hh.zero i j hij]
  simp only [convolve,T,sum_sub_distrib,← mul_sum,← sum_mul]

private theorem pair_nn (hfg : Precedes f g) (hh : Kernel h) {i j : ℕ} (hij : i ≤ j)
    (a b : ℕ) : 0 ≤ pairSum f g h i j a b := by
  rcases le_total a b with he|he
  · exact mul_nonneg (sub_nonneg.mpr (hfg _ _ he)) (sub_nonneg.mpr (hh.translate he hij))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfg _ _ he))
      (sub_nonpos.mpr (hh.translate he hij))

theorem Precedes.product (hfg : Precedes f g) (hh : Kernel h) :
    Precedes (f ⊛ h) (g ⊛ h) := by
  intro i j hij
  have ht : 0 ≤ 2*((f ⊛ h) i*(g ⊛ h) j - (f ⊛ h) j*(g ⊛ h) i) := by
    rw [← sum_formula f g h hh hij]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn hfg hh hij _ _
  linarith only [ht]

theorem Precedes.product_strict (hfg : Precedes f g) (hh : Kernel h) {i j a b : ℕ}
    (hij : i ≤ j) (ha : a ≤ j) (hb : b ≤ j)
    (hu : f b*g a < f a*g b) (hv : h (i-b)*h (j-a) < h (i-a)*h (j-b)) :
    (f ⊛ h) j*(g ⊛ h) i < (f ⊛ h) i*(g ⊛ h) j := by
  have ht : 0 < 2*((f ⊛ h) i*(g ⊛ h) j - (f ⊛ h) j*(g ⊛ h) i) := by
    rw [← sum_formula f g h hh hij]
    apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => pair_nn hfg hh hij _ _)
    refine ⟨a,mem_range.mpr (by omega),sum_pos' (fun _ _ => pair_nn hfg hh hij _ _) ?_⟩
    exact ⟨b,mem_range.mpr (by omega),mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)⟩
  linarith only [ht]

end Patterns.Length
