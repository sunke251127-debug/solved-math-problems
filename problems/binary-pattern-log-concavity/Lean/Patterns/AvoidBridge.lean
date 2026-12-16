import Patterns.AvoidBound
import Patterns.RunRate

/-! Transfer a finite cross-product bound to both gap conventions.
Only the proof of the determinant bound uses weight zero. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (w : Family)

def total (n : ℕ) := n-w.offset+1

theorem track_words (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k = Avoid.track w.model (w.a+w.b) (k+w.model.rowShift)
      (k+w.model.degreeShift) (w.total n) := by
  have h : w.offset ≤ n := by unfold offset; split <;> omega
  rw [w.words_eq_entry _ _ hn,entry,row_shift,if_pos h,total,Avoid.track]

def finiteCross (n k : ℕ) : Prop :=
  let s := k+w.model.degreeShift
  let r := k+w.model.rowShift
  s < w.total n ∧
  ((s:ℝ)+1)*((w.total n:ℝ)-s)*mass w.model r^2 *
    w.words n (k-1) * w.words n (k+1) ≤
  (s:ℝ)*((w.total n:ℝ)-s-1)*
    (mass w.model (k-1+w.model.rowShift)*mass w.model (k+1+w.model.rowShift)) *
    w.words n k^2

theorem avoid_cross (hz : w.z=0) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hb : 0 < w.words n k) :
    w.finiteCross n k := by
  have hp : w.model.p = ((w.a+w.b:ℕ):ℝ) := by simp [model]
  have ht := w.shifts k
  have he (a : ℕ) : k-1+a+1=k+a := by omega
  have hu (a : ℕ) : k-1+a+2=k+1+a := by omega
  rw [w.track_words _ _ hn] at hb
  have H := Avoid.track_bound w.model (w.a+w.b) w.hp hp hz
    (k-1+w.model.rowShift) (k-1+w.model.degreeShift) (w.total n)
    (by omega) (by rwa [he,he])
  unfold finiteCross
  rw [w.track_words _ _ hn,w.track_words _ _ hn,w.track_words _ _ hn]
  simpa only [he,hu] using H

theorem slope_identity (useDegree : Bool) (k : ℕ) :
    w.slopeFactor useDegree k =
    ((if useDegree then (k:ℝ)+w.model.degreeShift else k) + 1) /
      ((k:ℝ)+w.model.degreeShift+1)*w.weightFactor k := by
  unfold slopeFactor scale correction
  cases useDegree
  · simp only [Bool.false_eq_true,if_false]
    rw [show (k:ℝ)+1+w.model.degreeShift=(k:ℝ)+w.model.degreeShift+1 by ring]
  · simp only [if_true,add_zero]
    rw [div_self (by positivity : (k:ℝ)+1 ≠ 0),
      div_self (by positivity : (k:ℝ)+w.model.degreeShift+1 ≠ 0)]

private theorem margin_algebra (a b c s t l r u y : ℝ)
    (hb : 0 < b) (hy : 0 < y) (ht : s < t) (hs : 0 < s) (hu : 0 < u)
    (h : (s+1)*(t-s)*y^2*a*c ≤ s*(t-s-1)*(l*r)*b^2) :
    u-u/(s+1)*(s*l*r/y^2) + (u/(s+1)*(s*l*r/y^2))/(t-s) ≤
      u*(1-a*c/b^2) := by
  have hd := sub_pos.mpr ht
  field_simp
  linarith only [h]

theorem gap_margin (useDegree : Bool) (n k : ℕ)
    (hk : 1 ≤ k) (hb : 0 < w.words n k) (hf : w.finiteCross n k) :
    column w.model (w.correction useDegree) k +
      w.slopeFactor useDegree k / ((w.total n:ℝ)-((k:ℝ)+w.model.degreeShift))
      ≤ w.gap useDegree n k := by
  have he := w.slopeFactor_eq useDegree k hk
  rw [show column w.model (w.correction useDegree) k =
      ((if useDegree then (k:ℝ)+w.model.degreeShift else k)+1) - w.slopeFactor useDegree k
      by linarith only [he],w.slope_identity,weightFactor,gap]
  obtain ⟨ht,hx⟩ := hf
  simp only [Nat.cast_add] at hx
  have hk' : 0 < k := hk
  apply margin_algebra _ _ _ _ _ _ _ _ _ hb (mass_pos _ _) (by exact_mod_cast ht)
    (by positivity) _ hx
  split <;> positivity

end Patterns.Weighted.Family
