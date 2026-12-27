import ChainSpan
import WideDifference

/-! Support and the two extreme coefficients for the exceptional step. -/
namespace Hex.Honey.Charge
open Polynomial
local notation "x" => (X : ℕ[X])

private theorem topA : Span (52+172*x+240*x^2+160*x^3+44*x^4+4*x^5) 5 4 := by
  have h := ((((((Span.base (a:=4) (by decide)).push (b:=44) (by decide)).push
    (b:=160) (by decide)).push (b:=240) (by decide)).push (b:=172) (by decide)).push
    (b:=52) (by decide))
  norm_num at h
  convert h using 1
  ring

private theorem topB : Span (74+210*x+280*x^2+200*x^3+62*x^4+6*x^5) 5 6 := by
  have h := ((((((Span.base (a:=6) (by decide)).push (b:=62) (by decide)).push
    (b:=200) (by decide)).push (b:=280) (by decide)).push (b:=210) (by decide)).push
    (b:=74) (by decide))
  norm_num at h
  convert h using 1
  ring

theorem travel_span (l r : ℕ) :
    let v := travel x (wideStride (after 0 x l) x) r
    Span v.a (3+5*(l+1+r)) (2*4^(l+1+r)) ∧ ∃ c, Span v.b (1+5*(l+1+r)) c := by
  induction r with
  | zero =>
    obtain ⟨p,c,q⟩ := after_span 0 l
    obtain ⟨_,u,t⟩ := stride_span (v:=after 0 x l) p q
    have w := Span.base (a:=2) (by decide)
    norm_num at w
    refine ⟨?_,_,by simpa only [zero_add] using w.mul t⟩
    have y := (p.mul topA).extra (q.mul topB) (by omega)
    rw [Nat.add_zero,show 3+5*(l+1)=3+5*l+5 by omega,pow_succ,← mul_assoc]
    exact y
  | succ r ih =>
    dsimp only [travel,← add_assoc]
    obtain ⟨p,c,q⟩ := ih
    exact stride_span (v:=travel x (wideStride (after 0 x l) x) r) p q

theorem moved_span (l r : ℕ) : Span (moved l r x) (3+5*(l+1+r)) (2*4^(l+1+r)) := by
  obtain ⟨p,c,q⟩ := travel_span l r
  exact p.extra (one_x.mul q) (by omega)

theorem map_moved {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (l r : ℕ) (z : R) : f (moved l r z)=moved l r (f z) := by
  have u : f (after 0 z l).a=(after 0 (f z) l).a ∧
      f (after 0 z l).b=(after 0 (f z) l).b := by
    induction l with
    | zero => simp [after,seed,map_ofNat]
    | succ l ih => simp [after,stride,ih,map_ofNat]
  let v {T : Type} [CommSemiring T] (s : T) := travel s (wideStride (after 0 s l) s)
  have h : f (v z r).a=(v (f z) r).a ∧ f (v z r).b=(v (f z) r).b := by
    unfold v
    induction r with
    | zero => simp [travel,wideStride,stride,u,map_ofNat]
    | succ r ih => simp [travel,stride,ih,map_ofNat]
  unfold v at h
  simp [moved,finish,h]

theorem moved_zero (l r : ℕ) : (moved l r x).coeff 0=bottom l r := by
  change constantCoeff (moved l r x)=bottom l r
  have h : constantCoeff x=0 := by change coeff x 0=0; simp
  rw [map_moved,h,bottom]

theorem pos_least (l : ℕ) : 0<least 0 l := by
  have h : constantCoeff x=0 := by change coeff x 0=0; simp
  rw [least,← show constantCoeff (Q 0 l x)=Q 0 l (0:ℕ) by rw [map_Q,h]]
  exact (Q_span 0 l).pos 0 (by omega)

end Hex.Honey.Charge
