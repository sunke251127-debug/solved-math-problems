import Fold
namespace Hex.Honey
open Finset
abbrev low (g : I) := !tint g
abbrev anchor (p : Pt) (g : I) := corner p (g+1)
abbrev extra (p : Pt) (g : I) := corner (leafL p g) (g+2)
theorem low_opp (g : I) : low (g+3)= !low g := by rw [low,low,tint_flip]
theorem opp_opp (g : I) : g+3+3=g := by
  exact (show ∀ i : I, i+3+3=i by decide +kernel) _
theorem step12 (g : I) : g+1+1=g+2 := (show ∀ i : I, i+1+1=i+2 by decide +kernel) _
theorem step23 (g : I) : g+2+1=g+3 := (show ∀ i : I, i+2+1=i+3 by decide +kernel) _
theorem step34 (g : I) : g+3+1=g+4 := (show ∀ i : I, i+3+1=i+4 by decide +kernel) _
theorem step45 (g : I) : g+4+1=g+5 := (show ∀ i : I, i+4+1=i+5 by decide +kernel) _
theorem step50 (g : I) : g+5+1=g := (show ∀ i : I, i+5+1=i by decide +kernel) _
theorem step24 (g : I) : g+2+2=g+4 := (show ∀ i : I, i+2+2=i+4 by decide +kernel) _
theorem step35 (g : I) : g+3+2=g+5 := (show ∀ i : I, i+3+2=i+5 by decide +kernel) _
theorem step20 (g : I) : g+2+4=g := (show ∀ i : I, i+2+4=i by decide +kernel) _
theorem step21 (g : I) : g+2+5=g+1 := (show ∀ i : I, i+2+5=i+1 by decide +kernel) _
theorem step25 (g : I) : g+2+3=g+5 := (show ∀ i : I, i+2+3=i+5 by decide +kernel) _

theorem extra_r (p : Pt) (g : I) :
    corner (leafR p g) g=extra p g := by
  have h := corner_other (leafL p g) (g+2)
  rw [step23,between_leaves,step20] at h
  exact h
theorem back_l (p : Pt) (g : I) :
    corner (leafL p g) (g+3)=anchor p g := by
  have h := corner_swap p (g+1)
  rw [(show ∀ i : I, i+1+2=i+3 by decide +kernel)] at h
  exact h
theorem back_r (p : Pt) (g : I) :
    corner (leafR p g) (g+5)=anchor p g := by
  have h := corner_other p (g+1)
  rw [step12,(show ∀ i : I, i+1+4=i+5 by decide +kernel)] at h
  exact h
theorem wing_l (p : Pt) (g : I) :
    corner (leafL p g) (g+4)=corner p g := corner_other ..
theorem wing_r (p : Pt) (g : I) :
    corner (leafR p g) (g+4)=corner p (g+2) := by
  have h := corner_swap p (g+2)
  rw [step24] at h
  exact h
theorem extra_third (p : Pt) (g : I) :
    third (leafL p g) (g+2)=side (leafR p g) (g+1) := by
  rw [third_eq,step23,between_leaves,step21]
theorem wing_third (p : Pt) (g : I) :
    third p (g+2)=side (leafR p g) (g+4) := by
  rw [third,step24]

theorem fold_flags {m : Mask} {g : I} (a : Fold m g) :
    flag m g=true ∧ flag m (g+1)=true ∧ flag m (g+2)=false ∧
      flag m (g+3)=false ∧ flag m (g+4)=false ∧ flag m (g+5)=true := by
  simp [flag,step12,step23,step34,step45,step50,a.on0,a.on1,a.off2,a.off3,a.off4,a.off5]
end Hex.Honey
