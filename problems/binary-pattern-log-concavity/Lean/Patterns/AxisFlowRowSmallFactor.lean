import Patterns.DimerPathMark

/-!
# A small factor for every even path

A path on 2m vertices has one perfect matching. Thus
its highest coefficient is one. If a factor starts
with weight above one, remove it and continue with
an upper bound of one on the next coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum

variable {m : ℕ}

namespace RowNewton

theorem top_even (m : ℕ) : (path (2*m)).coeff m=1 := by
  induction m with
  | zero => simp [path]
  | succ m ih =>
    have hd := path_degree (2*m+1)
    rw [Nat.mul_succ,path,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega),
      zero_add,coeff_X_mul,ih]

theorem top_series (a : ℝ) (v : List ℝ) :
    (series (a::v)).coeff (v.length+1)=a*(series v).coeff v.length := by
  have hd := series_degree v
  rw [series,PathSpectrum.factor,add_mul,one_mul,mul_assoc,coeff_add,
    coeff_C_mul,coeff_X_mul,coeff_eq_zero_of_natDegree_lt (show
      (series v).natDegree < v.length+1 by omega),add_zero]

theorem small_head {v : List ℝ} (hv : InRange v) (hl : 0 < v.length)
    (hc : (series v).coeff v.length ≤ 1) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 1 ∧ InRange w ∧
      w.length+1=v.length ∧ series v=series (a::w) := by
  induction v with
  | nil => simp at hl
  | cons a v ih =>
    have ha := hv a (by simp)
    have ht : InRange v := fun b hb => hv _ (List.mem_cons_of_mem _ hb)
    rcases le_or_gt a 1 with he|he
    · exact ⟨a,v,ha.1,he,ht,rfl,rfl⟩
    rw [List.length_cons,top_series] at hc
    have hn : 0 < v.length := by
      by_contra! hh
      have hz : v=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz,series] at hc
      exact he.not_ge hc
    have hu : (series v).coeff v.length ≤ 1 := by
      by_contra! hu
      nlinarith only [he,hu,hc]
    obtain ⟨b,w,hb,hb',hw,hs,hr⟩ := ih ht hn hu
    refine ⟨b,a::w,hb,hb',?_,by simp only [List.length_cons]; omega,?_⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|h'
      · exact ha
      exact hw c h'
    rw [series,hr,series,series,series,mul_left_comm]

theorem even_split (hm : 0 < m) :
    ∃ (a : ℝ) (w : List ℝ), 0 ≤ a ∧ a ≤ 1 ∧ InRange w ∧
      w.length+1=m ∧ path (2*m)=series (a::w) := by
  obtain ⟨v,hv,hl,he⟩ := path_split (2*m)
  have hu : v.length=m := by omega
  have ht : (series v).coeff v.length ≤ 1 := by rw [hu,← he,top_even]
  obtain ⟨a,w,ha,hb,hw,hs,hr⟩ := small_head hv (by omega) ht
  exact ⟨a,w,ha,hb,hw,by omega,he.trans hr⟩

end RowNewton

end Patterns.Weighted.AxisFlow
