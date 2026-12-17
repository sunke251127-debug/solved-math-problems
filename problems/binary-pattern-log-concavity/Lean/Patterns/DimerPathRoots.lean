import Patterns.DimerPath

/-! Every complex zero of the path activity is real and smaller
than −1/4. A two-step identity for the imaginary part handles the
nonreal half planes simultaneously. -/

noncomputable section
namespace Patterns.Weighted.PathSpectrum
open Polynomial
open scoped ComplexConjugate

def complexPath (x : ℂ) (n : ℕ) := eval x ((path n).map Complex.ofRealHom)

theorem complex_next (x : ℂ) (n : ℕ) :
    complexPath x (n+2)=complexPath x (n+1)+x*complexPath x n := by
  simp [complexPath,path]

def area (x u v : ℂ) : ℝ := x.im*(u*conj v).im

theorem area_step (x v w : ℂ) :
    area x (v+x*w+x*v) (v+x*w)=x.im^2*Complex.normSq v+Complex.normSq x*area x v w := by
  simp only [area,Complex.mul_im,Complex.conj_im,Complex.conj_re,Complex.add_im,
    Complex.add_re,Complex.mul_re,Complex.normSq_apply]
  ring

theorem nonreal (x : ℂ) (hx : x.im ≠ 0) (n : ℕ) :
    complexPath x n ≠ 0 ∧ 0 ≤ area x (complexPath x (n+1)) (complexPath x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [complexPath,path,area]
    | 1 => simp [complexPath,path,area,mul_self_nonneg]
    | n+2 =>
      have pos (k : ℕ) (hk : k ≤ n) :
          0 < area x (complexPath x (k+3)) (complexPath x (k+2)) := by
        have ht := ih (k+1) (by omega)
        rw [show k+3=k+1+2 by omega,complex_next,complex_next,area_step]
        exact add_pos_of_pos_of_nonneg
          (mul_pos (sq_pos_of_ne_zero hx) (Complex.normSq_pos.mpr ht.1))
          (mul_nonneg (Complex.normSq_nonneg _) (ih k (by omega)).2)
      constructor
      · intro h
        have := pos n (by omega)
        simp [area,h] at this
      exact (pos n (by omega)).le

theorem path_pos (x : ℝ) (hx : -(1/4) ≤ x) (n : ℕ) :
    0 < eval x (path n) ∧ eval x (path n) ≤ 2*eval x (path (n+1)) := by
  induction n with
  | zero => norm_num [path]
  | succ n ih =>
    rw [show path (n+1+1)=path (n+1)+X*path n by rw [path],eval_add,eval_mul,eval_X]
    constructor
    · linarith only [ih.1,ih.2]
    linarith only [ih.2,mul_le_mul_of_nonneg_right hx ih.1.le]

def Confined (P : ℝ[X]) :=
  ∀ x : ℂ, (P.map Complex.ofRealHom).IsRoot x → ∃ t : ℝ, t < -(1/4) ∧ x=t

theorem path_confined (n : ℕ) : Confined (path n) := by
  intro x hx
  have hi : x.im=0 := by_contra fun h => (nonreal x h n).1 hx
  have he : x=Complex.ofRealHom x.re := Complex.ext rfl hi
  refine ⟨x.re,?_,he⟩
  by_contra! ht
  have hh := hx
  rw [IsRoot.def,he,eval_map_apply] at hh
  exact (path_pos x.re ht n).1.ne' (by simpa using hh)

end Patterns.Weighted.PathSpectrum
