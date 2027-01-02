import Patterns.SmallSignAll

noncomputable section
open Patterns.Weighted Patterns.Weighted.SmallSign

private def iv : Axis.Center := ⟨true,true,0,5,11,4,by decide,by decide,by decide⟩
private def ii : Axis.Center := ⟨false,true,3,2,15,5,by decide,by decide,by decide⟩

example : det iv 1 < 0 :=
  (negative (c:=iv) (m:=0) (by decide) (by decide) (by decide)).2.2.1

example : ∃ z : ℝ, 0 < z ∧ DimerSign.wordDet iv z=0 :=
  lower_odd_root (c:=iv) (m:=0) (by decide) (by decide) (by decide)

example : det ii 3 < 0 :=
  (negative (c:=ii) (m:=1) (by decide) (by decide) (by decide)).2.2.1

example : det ii 4 = 0 :=
  (negative (c:=ii) (m:=1) (by decide) (by decide) (by decide)).2.2.2 _ (by decide)

example (t : ℤ) :
    (1*left 0 t 1+Y 0 t 0)*((1+1)*right 0 t 1+Z 0 t 1 0) ≤
      X 0 t 1*(1*(1+1)*grid 0 t 1+2*1*line 0 t 1) :=
  even_boundary (s:=0) (l:=1) le_rfl (by norm_num [order]) le_rfl t
