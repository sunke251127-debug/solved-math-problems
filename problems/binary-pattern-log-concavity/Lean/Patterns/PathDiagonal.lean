import Patterns.PathNewton
import Patterns.PathTotal

/-! Two reverse minors and one vertical Newton inequality. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

theorem rectangle (n r s e : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (hs : 1 ≤ s)
    (he : 1 ≤ e) (hen : n=(r+1)/2+s+e) (hu : 0 < w.entry n r s) :
    ((s:ℝ)+1)*((e:ℝ)+1)*(w.entry n (r-1) (s-1)*w.entry n (r+1) (s+1)) ≤
      (s:ℝ)*e*(w.entry n (r-1) s*w.entry n (r+1) s) := by
  have hl := w.entry_minor n (r-1) (s-1)
  rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs] at hl
  have hr' := w.entry_minor n r s
  have hv := w.newton n r s hrn hr hs (by omega)
  rw [show n-(r+1)/2-s=e by omega] at hv
  have hb := mul_le_mul hl hr' (mul_nonneg hu.le (w.entry_nn _ _ _))
    (mul_nonneg (w.entry_nn _ _ _) (w.entry_nn _ _ _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((s:ℝ)+1)*((e:ℝ)+1) by positivity)
  have hn := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (w.entry_nn n (r-1) s) (w.entry_nn n (r+1) s))
  nlinarith only [hm,hn]

/-- The case of a one-vertex center, with degree one or two. -/
theorem first_comparison (n s e : ℕ) (hs : s ≤ 2) (hn : n=1+s+e)
    (hu : 0 < w.entry n 1 s) :
    (e:ℝ)*w.total 1^2*(w.entry n 0 s*w.entry n 2 s) <
      ((e:ℝ)+1)*(w.total 0*w.total 2)*w.entry n 1 s^2 := by
  have he : test n s 0*((e:ℝ)+1) = test n s 1*((e:ℝ)+1+s) := by
    have h := (Nat.choose_mul_succ_eq (n-1) s).symm
    rw [show n-1+1=n by omega, show n-s=e+1 by omega] at h
    rw [test,test,Nat.sub_zero,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_add,
      show e+1+s=n by omega]
    exact_mod_cast h
  simp only [entry,value_zero,value_one,value_two,total_one,total_two,total_zero,
    one_pow,mul_one,one_mul] at hu ⊢
  have hcl : w.c*(s:ℝ) ≤ 1+w.c := by
    have hh' : (s:ℝ) ≤ 2 := by exact_mod_cast hs
    nlinarith only [w.hc, mul_le_mul_of_nonneg_left hh' w.c_nn]
  have hz : (e:ℝ)*w.c*test n s 0 < ((e:ℝ)*w.c+1+w.c)*test n s 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (e:ℝ)+1 by positivity)
    have hpos := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one w.c_nn) hu
    nlinarith only [congrArg (fun x => x*(e:ℝ)*w.c) he,hpos,
      mul_le_mul_of_nonneg_left hcl (mul_nonneg (Nat.cast_nonneg e) hu.le)]
  have hminor := test_ordered n s 0 1 (by decide)
  nlinarith only [mul_lt_mul_of_pos_right hz hu, mul_le_mul_of_nonneg_left hminor (Nat.cast_nonneg e)]

end Law
end Patterns.EdgePath
