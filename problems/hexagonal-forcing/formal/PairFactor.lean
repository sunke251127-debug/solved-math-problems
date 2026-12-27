import PairTransfer

/-! Exact normalization of the scalar transfer for a finite word. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

omit [CommRing R] in
theorem vec_eq {v w : Vec R} (e : v.a=w.a) (h : v.b=w.b) : v=w := by
  cases v; cases w
  congr

theorem norm_seed (z : R) (e : d≤3) :
    scale 4 (seed d z)=scale (2^d*(1+z)) (panel z d (start z)) := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;>
    apply vec_eq <;> norm_num [scale,seed,panel,amount,start,delta] <;> ring

theorem norm_grow (z : R) (e : d≤3) (v : Vec R) :
    scale 4 (grow d v z)=scale (2^d*(1+z)) (panel z d (joint z v)) := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;>
    apply vec_eq <;> norm_num [scale,grow,gain,stride,panel,amount,joint,delta] <;> ring

theorem grow_scale (z c : R) (d : ℕ) (v : Vec R) :
    grow d (scale c v) z=scale c (grow d v z) := by
  apply vec_eq <;> simp only [grow,scale,stride,gain] <;> ring

theorem journey_scale (z c : R) (W : List ℕ) (v : Vec R) :
    journey z (scale c v) W=scale c (journey z v W) := by
  induction W generalizing v with
  | nil => rfl
  | cons d L ih => rw [journey,grow_scale,ih,journey]

theorem finish_scale (z c : R) (W : List ℕ) (v : Vec R) :
    finish (journey z (scale c v) W) z=c*finish (journey z v W) z := by
  rw [journey_scale]
  simp only [scale,finish]
  ring

theorem finish_panel (z : R) (W : List ℕ) (e : W.sum≤3) (d : ℕ) (u : Vec R) :
    4^W.length*finish (journey z (panel z d u) W) z=
      2^W.sum*(1+z)^W.length*line z (d::W) u (start z) := by
  induction W generalizing u d with
  | nil => simp [journey,finish,line,across,dot,start]; ring
  | cons b L ih =>
    rw [List.sum_cons] at e
    rw [journey,List.length_cons,List.sum_cons,pow_succ,mul_assoc,← finish_scale,
      norm_grow z (show b≤3 by omega),finish_scale,line_tail _ _ (by simp)]
    have h := ih (by omega) b (advance z d u)
    rw [advance] at h ⊢
    rw [pow_add,pow_succ]
    linear_combination 2^b*(1+z)*h

theorem factor (z : R) (W : List ℕ) (e : W.sum≤3) :
    4^W.length*series z W=2^W.sum*(1+z)^W.length*line z W (start z) (start z) := by
  cases W with
  | nil => simp [series,line]
  | cons d L =>
    rw [List.sum_cons] at e
    rw [series,List.length_cons,List.sum_cons,pow_succ,mul_assoc,← finish_scale,
      norm_seed z (show d≤3 by omega),finish_scale,pow_add,pow_succ]
    linear_combination 2^d*(1+z)*finish_panel z L (by omega) d (start z)

end Hex.Honey.Radial