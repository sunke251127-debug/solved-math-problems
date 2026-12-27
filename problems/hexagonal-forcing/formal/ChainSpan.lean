import PositiveSpan
import OpenLaw

/-! No missing exponents. Only the top-left entry of each stride
can contribute to the very last coefficient. -/
namespace Hex.Honey.Charge
open Polynomial
local notation "x" => (X : ℕ[X])

theorem one_x : Span (1+x) 1 1 := by
  have h := ((Span.base (a:=1) (by decide)).push (b:=1) (by decide))
  norm_num at h
  exact h

private theorem upperLeft : Span (4*(1+x)*(x^4+6*x^3+15*x^2+14*x+6)) 5 4 := by
  have h := ((((((Span.base (a:=4) (by decide)).push (b:=28) (by decide)).push (b:=84) (by decide)).push (b:=116) (by decide)).push (b:=80) (by decide)).push (b:=24) (by decide))
  norm_num at h
  convert h using 1
  ring

private theorem lowerLeft : Span (2*(1+x)*(3*x^4+16*x^3+36*x^2+32*x+17)) 5 6 := by
  have h := ((((((Span.base (a:=6) (by decide)).push (b:=38) (by decide)).push (b:=104) (by decide)).push (b:=136) (by decide)).push (b:=98) (by decide)).push (b:=34) (by decide))
  norm_num at h
  convert h using 1
  ring

theorem upperRight : Span (8*(1+x)^3) 3 8 := by
  have h := ((((Span.base (a:=8) (by decide)).push (b:=24) (by decide)).push (b:=24) (by decide)).push (b:=8) (by decide))
  norm_num at h
  convert h using 1
  ring

theorem lowerRight : Span (4*(1+x)*(3*x^2+4*x+3)) 3 12 := by
  have h := ((((Span.base (a:=12) (by decide)).push (b:=28) (by decide)).push (b:=28) (by decide)).push (b:=12) (by decide))
  norm_num at h
  convert h using 1
  ring

private theorem seed_span (r : ℕ) :
    Span (seed r x).a 3 2 ∧ ∃ c, Span (seed r x).b 1 c := by
  let u := 2^(r+1)
  have d : 0 < (u:ℕ) := Nat.two_pow_pos _
  have t := Span.base (a:=2) (by decide)
  have g := (Span.base (a:=1) (by decide)).push (b:=3*u-1) (by omega)
  norm_num at t g
  rw [add_comm] at g
  refine ⟨?_,_,(t.mul one_x).mul (Span.base d)⟩
  simp only [seed,sq]
  exact (t.mul (one_x.mul one_x)).mul g

theorem stride_span {v : Vec ℕ[X]} {n c : ℕ} (a : Span v.a (3+5*n) (2*4^n))
    (b : Span v.b (1+5*n) c) :
    Span (stride v x).a (3+5*(n+1)) (2*4^(n+1)) ∧
      ∃ t, Span (stride v x).b (1+5*(n+1)) t := by
  have t := (a.mul upperLeft).extra (b.mul lowerLeft) (by omega)
  have u := (a.mul upperRight).extra (b.mul lowerRight) (by omega)
  rw [show 3+5*(n+1)=3+5*n+5 by omega,show 1+5*(n+1)=3+5*n+3 by omega,pow_succ,
    ← mul_assoc]
  exact ⟨t,_,u⟩

theorem after_span (r n : ℕ) :
    Span (after r x n).a (3+5*n) (2*4^n) ∧ ∃ c, Span (after r x n).b (1+5*n) c := by
  induction n with
  | zero => simpa [after] using seed_span r
  | succ n ih =>
    obtain ⟨a,c,b⟩ := ih
    exact stride_span (v:=after r x n) a b

theorem Q_span (r n : ℕ) : Span (Q r n x) (3+5*n) (2*4^n) := by
  obtain ⟨a,c,b⟩ := after_span r n
  exact a.extra (one_x.mul b) (by omega)

theorem ClosedLaw.support {A : Finset Pt} {r n : ℕ} (l : ClosedLaw A r n) (j : ℕ) :
    0 < frequency A j ↔ 3+r+4*n ≤ j ∧ j ≤ 3+r+4*n+(3+5*n) := by
  rw [l.bins,full,coeff_X_pow_mul']
  have a := Q_span r n
  split
  next h =>
    by_cases b : j-(3+r+4*n) ≤ 3+5*n
    · exact iff_of_true (a.pos _ b) (by omega)
    rw [a.zero _ (by omega)]
    omega
  omega

theorem ClosedLaw.top {A : Finset Pt} {r n : ℕ} (l : ClosedLaw A r n) :
    frequency A (3+r+4*n+(3+5*n))=2*4^n := by
  rw [l.bins,full,add_comm (3+r+4*n),coeff_X_pow_mul]
  exact (Q_span r n).last

end Hex.Honey.Charge
