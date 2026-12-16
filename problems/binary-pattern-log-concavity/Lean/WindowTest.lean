import Patterns

/-! Parameter boxes need both possible extremes. These tests evaluate
the retained constants separately from the word-level infimum. -/

noncomputable section
namespace Patterns.Weighted.Window

private def restricted : Box :=
  ⟨true,true,1,3,le_rfl,by decide,1/4,1/4,by norm_num,le_rfl,by norm_num⟩

example : restricted.best false 2 = 1029/1369 := by
  norm_num [restricted,Box.best,Box.near,Box.far,Box.low,Box.high,Box.weight,Box.two,
    Family.best,Family.model,Family.correction,cutoff,column,scale,gamma,mass,det]

example : (restricted.near 2).best false 2 = 7/9 := by
  norm_num [restricted,Box.near,Box.low,Box.weight,Family.best,Family.model,
    Family.correction,cutoff,column,scale,gamma,mass,det]

example : classConstant true true 1 le_rfl false 2 = 4/9 := by
  norm_num [classConstant,allFrom,Box.best,Box.near,Box.far,Box.low,Box.high,Box.weight,
    Box.two,Family.best,Family.model,Family.correction,cutoff,column,scale,gamma,mass,det]

example : sInf {x : ℝ | ∃ (w : Family) (n k : ℕ), (w.base=true ∧ w.start=false ∧ 1 ≤ w.a+w.b) ∧
    1 ≤ n ∧ 1 ≤ k ∧ 0 < w.words n k ∧ Box.region w n k ∧ x = w.gap false n k} = 7/8 :=
  (allFrom_sInf true false 1 le_rfl false 1 le_rfl).trans three_up

example (w : Family) (hl : 2 ≤ w.a+w.b)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hi : 0 < w.words n k) (hr : Box.region w n k) :
    (1:ℝ)/3 < w.gap false n k := by
  have hw := (allFrom_iff w.base w.start 2 (by decide) w).mpr ⟨rfl,rfl,hl⟩
  have h := (allFrom w.base w.start 2 (by decide)).strict false 1 le_rfl w hw n k hn hk hi hr
  apply lt_of_le_of_lt _ h
  change _ ≤ classConstant w.base w.start 2 (by decide) false 1
  rw [four_all]
  split_ifs <;> norm_num

end Patterns.Weighted.Window
