import Patterns.AxisFlowRowSmallFactor

/-!
# One small spectral weight on an odd path

On a path of size 2m+1 there are m+1 maximum matchings.
This is at most two to the power m, so one weight is at
most two and can share a block with the single tile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum

variable {m : ℕ}

namespace RowNewton

theorem top_odd (m : ℕ) : (path (2*m+1)).coeff m=(m:ℝ)+1 := by
  induction m with
  | zero => simp [path]
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega,path,coeff_add,coeff_X_mul,ih,
      show 2*m+1+1=2*(m+1) by omega,top_even,Nat.cast_succ]
    ring

theorem odd_top_bound (m : ℕ) : (m:ℝ)+1 ≤ 2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) m]

theorem odd_head {v : List ℝ} (hv : InRange v) (hl : 0 < v.length)
    (hc : (series v).coeff v.length ≤ 2^v.length) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 2 ∧ InRange w ∧
      w.length+1=v.length ∧ series v=series (a::w) := by
  induction v with
  | nil => simp at hl
  | cons a v ih =>
    have ha := hv a (by simp)
    have ht : InRange v := fun b hb => hv _ (List.mem_cons_of_mem _ hb)
    rcases le_or_gt a 2 with he|he
    · exact ⟨a,v,ha.1,he,ht,rfl,rfl⟩
    rw [List.length_cons,top_series,pow_succ] at hc
    have hn : 0 < v.length := by
      by_contra! hh
      have hz : v=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz,series] at hc
      exact he.not_ge hc
    have hu : (series v).coeff v.length ≤ 2^v.length := by
      by_contra! hu
      exact (show (2:ℝ)^v.length*2 < a*(series v).coeff v.length by
        rw [mul_comm ((2:ℝ)^v.length)]
        exact (mul_lt_mul_of_pos_right he (by positivity : 0 < (2:ℝ)^v.length)).trans
          (mul_lt_mul_of_pos_left hu (by linarith))).not_ge hc
    obtain ⟨b,w,hb,hb',hw,hs,hr⟩ := ih ht hn hu
    refine ⟨b,a::w,hb,hb',?_,by simp only [List.length_cons]; omega,?_⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|h'
      · exact ha
      exact hw c h'
    rw [series,hr,series,series,series,mul_left_comm]

theorem odd_split (hm : 0 < m) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 2 ∧ InRange w ∧
      w.length+1=m ∧ path (2*m+1)=series (a::w) := by
  obtain ⟨v,hv,hl,he⟩ := path_split (2*m+1)
  have hu : v.length=m := by omega
  have ht : (series v).coeff v.length ≤ 2^v.length := by
    rw [hu,← he,top_odd]
    exact odd_top_bound _
  obtain ⟨a,w,ha,hb,hw,hs,hr⟩ := odd_head hv (by omega) ht
  exact ⟨a,w,ha,hb,hw,by omega,he.trans hr⟩

end RowNewton

end Patterns.Weighted.AxisFlow
