import WordStride
import ChainSpan

/-! No gaps and a common leading coefficient, without any bound on
the letters of the sequence. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

private theorem gainA :
    Span (28 + 92*X₀ + 124*X₀^2 + 76*X₀^3 + 16*X₀^4) 4 16 := by
  have h := (((((Span.base (a:=16) (by decide)).push (b:=76) (by decide)).push
    (b:=124) (by decide)).push (b:=92) (by decide)).push (b:=28) (by decide))
  norm_num at h
  convert h using 1
  ring

private theorem gainB :
    Span (40 + 112*X₀ + 144*X₀^2 + 96*X₀^3 + 24*X₀^4) 4 24 := by
  have h := (((((Span.base (a:=24) (by decide)).push (b:=96) (by decide)).push
    (b:=144) (by decide)).push (b:=112) (by decide)).push (b:=40) (by decide))
  norm_num at h
  convert h using 1
  ring

theorem grow_span {v : Vec ℕ[X]} {c : ℕ} (d : ℕ) (a : Span v.a (3+5*n) (2*4^n))
    (b : Span v.b (1+5*n) c) :
    Span (grow d v X₀).a (3+5*(n+1)) (2*4^(n+1)) ∧
      ∃ t, Span (grow d v X₀).b (1+5*(n+1)) t := by
  obtain ⟨s,t,g⟩ := stride_span (v:=v) a b
  have w := Span.base (a:=2^d) (Nat.two_pow_pos _)
  rw [Nat.cast_pow,Nat.cast_ofNat] at w
  refine ⟨?_,_,by simpa only [zero_add,grow] using w.mul g⟩
  cases d with
  | zero => rw [grow_zero];exact s
  | succ d =>
    have e : 0<2^(d+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos d; omega
    exact s.extra ((Span.base e).mul ((a.mul gainA).extra (b.mul gainB) (by omega))) (by omega)

theorem journey_span {v : Vec ℕ[X]} {c : ℕ} (W : List ℕ)
    (a : Span v.a (3+5*n) (2*4^n)) (b : Span v.b (1+5*n) c) :
    Span (journey X₀ v W).a (3+5*(n+W.length)) (2*4^(n+W.length)) ∧
      ∃ t, Span (journey X₀ v W).b (1+5*(n+W.length)) t := by
  induction W generalizing v n c with
  | nil => exact ⟨a,c,b⟩
  | cons d L ih =>
    obtain ⟨u,y,z⟩ := grow_span (v:=v) d a b
    rw [journey,List.length_cons,show n+(L.length+1)=n+1+L.length by omega]
    exact ih (v:=grow d v X₀) u z

theorem series_span (l : W.length=n+1) :
    Span (series X₀ W) (3+5*n) (2*4^n) := by
  cases W with
  | nil => simp at l
  | cons d L =>
    obtain ⟨a,c,b⟩ := after_span d 0
    obtain ⟨p,c,q⟩ := journey_span (v:=seed d X₀) L a b
    rw [List.length_cons] at l
    rw [zero_add,show L.length=n by omega] at p q
    exact p.extra (one_x.mul q) (by omega)

theorem word_support (l : W.length=n+1) (k j : ℕ) :
    0<readout k W j ↔ k≤j ∧ j≤k+(3+5*n) := by
  rw [readout,coeff_X_pow_mul']
  have a := series_span l
  split
  next h =>
    by_cases b : j-k ≤ 3+5*n
    · exact iff_of_true (a.pos _ b) (by omega)
    rw [a.zero _ (by omega)]
    omega
  omega

theorem word_top (l : W.length=n+1) (k : ℕ) : readout k W (k+(3+5*n))=2*4^n := by
  rw [readout,add_comm k,coeff_X_pow_mul]
  exact (series_span l).last

end Hex.Honey.Charge
