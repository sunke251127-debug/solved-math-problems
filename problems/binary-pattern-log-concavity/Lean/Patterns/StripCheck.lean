import Patterns.StripTable

/-! A positive integer lower bound for the entire residual
polynomial proves the strict inequality for every real hit weight. -/

noncomputable section
namespace Patterns.Weighted.Strip.Cert
open Finset LongRow

def total (p e : ℕ) : ℕ → P
  | 0 => [1]
  | 1 => [((p:ℤ)+e)]
  | j+2 => plus (scale p (total p e (j+1))) (0::total p e j)

def residual (p e j s n : ℕ) :=
  let r := j+e
  let a := count p e n (r-1) (s-1)
  let b := count p e n r s
  let c := count p e n (r+1) (s+1)
  let x := total p e (r-1)
  let y := total p e r
  let v := total p e (r+1)
  plus (scale s (times (times x v) (times b b)))
    (scale (-(s:ℤ)-1) (times (times y y) (times a c)))

def positive (p e j s n : ℕ) : Bool :=
  decide (0 < lower (residual p e j s n))

def block (p e j s : ℕ) : Bool :=
  (List.range (2*p*s*(s+1)-(s+j+2))).all (fun a => positive p e j s (s+j+2+a))

theorem value_total (m : Model) (p e r : ℕ) (hp : m.p=p) (he : m.boundary=e) :
    value m.z (total p e r)=mass m r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [value,total,mass]
    | 1 => simp [value,total,mass,hp,he]
    | i+2 =>
      rw [total,value_plus,value_scale,value,ih i (by omega),ih (i+1) (by omega),mass,hp]
      simp

theorem value_residual (w : Window) :
    value w.m.z (residual w.p w.e w.j w.s w.n) =
      (w.s:ℝ)*w.S*(w.B w.r)^2-
      w.C^2*((w.s:ℝ)+1)*(w.B (w.r-1)*w.B (w.r+1)) := by
  have hp : 1 ≤ w.p := by have := w.hp; omega
  have hc (s r : ℕ) := value_count w.m w.n w.p s r w.e hp w.he w.edge
  have ht (r : ℕ) := value_total w.m w.p w.e r w.width w.edge
  rw [w.B_at,w.B_prev,w.B_next]
  simp only [residual,value_plus,value_scale,value_times,ht,hc,Window.C,Window.S,Window.R,Window.r]
  push_cast
  ring

theorem block_correct (w : Window) (h : block w.p w.e w.j w.s=true) : w.target := by
  have hh := w.short
  have ht := w.enough
  rw [block,List.all_eq_true] at h
  specialize h (w.n-(w.s+w.j+2)) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le ht,positive] at h
  have h0 : (0:ℝ) < lower (residual w.p w.e w.j w.s w.n) := by
    exact_mod_cast of_decide_eq_true h
  have hv := h0.trans_le (lower_le w.m.z w.m.hz w.m.hz' _)
  rw [value_residual] at hv
  exact sub_pos.mp hv

end Patterns.Weighted.Strip.Cert
