import Patterns.DimerPathSplit

/-! Mark one linear factor. Its replacement has weight 4−a.
At odd size a single unpaired slot contributes the remaining weight 2. -/

noncomputable section
namespace Patterns.Weighted.PathSpectrum
open Polynomial
open scoped ComplexConjugate

def marked : List ℝ → ℝ[X]
  | [] => 0
  | a::s => C (4-a)*series s + factor a*marked s

theorem series_zero (s : List ℝ) : eval 0 (series s)=1 := by
  induction s with
  | nil => simp [series]
  | cons a s ih => simp [series,factor,ih]

theorem factor_degree (a : ℝ) : (factor a).natDegree ≤ 1 := by
  rcases eq_or_ne a 0 with h|h
  · simp [factor,h]
  exact le_of_eq (by simpa [factor] using natDegree_linear (b:=1) h)

theorem series_degree (s : List ℝ) : (series s).natDegree ≤ s.length := by
  induction s with
  | nil => simp [series]
  | cons a s ih =>
    rw [series,List.length_cons]
    exact natDegree_mul_le.trans (by have := factor_degree a; omega)

theorem marked_degree (a : ℝ) (s : List ℝ) : (marked (a::s)).natDegree ≤ s.length := by
  induction s generalizing a with
  | nil => simp [marked,series]
  | cons b s ih =>
    rw [marked]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact series_degree _)
    refine natDegree_mul_le.trans ?_
    have := factor_degree a
    have := ih b
    rw [List.length_cons]
    omega

theorem marked_identity (s : List ℝ) :
    marked s=4*(s.length:ℝ[X])*series s-(1+4*X)*derivative (series s) := by
  induction s with
  | nil => simp [marked,series]
  | cons a s ih =>
    rw [marked,series,ih,List.length_cons,factor,derivative_mul,derivative_add,derivative_mul,
      derivative_C,derivative_X,derivative_one,map_sub,map_ofNat]
    push_cast
    ring

theorem mark_path (s : List ℝ) (n : ℕ) (hl : s.length=(n+1)/2)
    (he : path (n+1)=series s) :
    ((n:ℝ[X])+2)*path n =
      (2*(((n+1)%2:ℕ):ℝ[X]))*series s+marked s := by
  have ht := derivative_path n
  rw [he] at ht
  rw [marked_identity]
  have hh : ((n:ℝ[X])+1) = 2*(s.length:ℝ[X])+(((n+1)%2:ℕ):ℝ[X]) := by
    exact_mod_cast (show n+1=2*s.length+(n+1)%2 by omega)
  linear_combination ht + 2*series s*hh

theorem mark_total (s : List ℝ) (n : ℕ) (hl : s.length=(n+1)/2)
    (he : path (n+1)=series s) :
    (n:ℝ)+2=2*(((n+1)%2:ℕ):ℝ)+eval 0 (marked s) := by
  have ht := congrArg (eval 0) (mark_path s n hl he)
  simpa [series_zero,path_at_zero] using ht

end Patterns.Weighted.PathSpectrum
