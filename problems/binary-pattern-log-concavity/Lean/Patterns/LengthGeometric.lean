import Patterns.LengthStrict

/-! A geometric prefix evaluates the weighted sum exactly. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s n b : ℕ}

theorem GeometricThrough.single (hg : GeometricThrough m b) (h : 0 < m 1)
    (hn : 1 ≤ n) (hu : n ≤ b) : m n = m 1*(m 2/m 1)^(n-1) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    apply mul_left_cancel₀ h.ne'
    rw [hg n hn hu,ih (by omega),show n+1-1=n-1+1 by omega,pow_succ]
    field_simp

private theorem parts_early (hm : Kernel m) (hs : 1 ≤ s) (hn : n < s) :
    parts m s n = 0 := by
  have hh := hm.factors s hs
  exact le_antisymm (not_lt.mp (fun h => hn.not_ge (hh.start n h))) (hh.reg.nn _)

theorem GeometricThrough.evaluate (hg : GeometricThrough m b) (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s ≤ n) (hu : n+1-s ≤ b) :
    parts m s n = (m 1)^s*(m 2/m 1)^(n-s)*parts unitPart s n := by
  induction s,hs using Nat.le_induction generalizing n with
  | base =>
    rw [parts_one,parts_one,unitPart,if_neg (by omega),mul_one,pow_one]
    exact hg.single h hn (by omega)
  | succ s hs ih =>
    rw [parts,parts]
    unfold convolve
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    by_cases he : i=0
    · simp [he,hm.zero,unitPart]
    by_cases hl : s ≤ n-i
    · rw [hg.single h (by omega : 1 ≤ i) (by omega),ih hl (by omega),
        unitPart,if_neg he,pow_succ,show n-(s+1)=i-1+(n-i-s) by omega,pow_add]
      ring
    · rw [parts_early hm hs (by omega : n-i < s),
        parts_early unit_kernel hs (by omega : n-i < s)]
      ring

theorem GeometricThrough.normalized (hg : GeometricThrough m b) (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s ≤ n) (hu : n+1-s ≤ b) :
    Length.normalized m n s = (m 1)^s*(m 2/m 1)^(n-s) := by
  have he : 0 < ((n-1).choose (s-1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)
  rw [Length.normalized,hg.evaluate hm h hs hn hu,unit_formula hs (by omega),
    mul_div_cancel_right₀ _ he.ne']

theorem GeometricThrough.equality (hg : GeometricThrough m b) (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s+2 ≤ n) (hu : n+1-s ≤ b) :
    Length.normalized m n s * Length.normalized m n (s+2) =
      Length.normalized m n (s+1)^2 := by
  rw [hg.normalized hm h hs (by omega) hu,
    hg.normalized hm h (by omega : 1 ≤ s+1) (by omega) (by omega),
    hg.normalized hm h (by omega : 1 ≤ s+2) hn (by omega),
    mul_mul_mul_comm,← pow_add,← pow_add,mul_pow,← pow_mul,← pow_mul,
    show s+(s+2)=(s+1)*2 by omega,show n-s+(n-(s+2))=(n-(s+1))*2 by omega]

end Patterns.Length
