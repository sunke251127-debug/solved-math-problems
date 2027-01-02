import Patterns.ManyRootsTable
import Patterns.ManyRootsIntervals
import Patterns.DimerSignGap

/-!
# Four distinct positive roots for an actual word determinant

Each root lies in a specified open interval. The identity for
all nonnegative weights gives the full list and rules out every
repeated root. It holds for all seventeen splits.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis DimerSign Set

variable {c : Center} {z : ℝ}

def delta64 := poly4 14400 (-63342202808862720) 21957427892471455239097152
  (-5388051095489835291239388177984) 276952319256259741124749597479066880

theorem Match64.determinant (h : Match64 c) (hz : 0 ≤ z) :
    wordDet c z = delta64 z := by
  rw [wordDet,h.score,show 18-1=17 by decide,show 18+1=19 by decide,
    h.middle hz,h.left hz,h.right hz]
  unfold delta64 poly4 poly3 poly2
  ring

theorem signs64 :
    0 < delta64 0 ∧ delta64 100000 < 0 ∧ 0 < delta64 1000000 ∧
    delta64 1000000000 < 0 ∧ 0 < delta64 10000000000000 := by
  norm_num [delta64,poly4,poly3,poly2]

theorem Match64.four (h : Match64 c) :
    ∃ s ∈ Ioo (0:ℝ) 100000, ∃ t ∈ Ioo (100000:ℝ) 1000000,
    ∃ u ∈ Ioo (1000000:ℝ) 1000000000, ∃ v ∈ Ioo (1000000000:ℝ) 10000000000000,
    ∀ z : ℝ, 0 ≤ z → wordDet c z = 14400*(z-s)*(z-t)*(z-u)*(z-v) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := signs64
  unfold delta64 at h₀ h₁ h₂ h₃ h₄
  obtain ⟨s,hs,t,ht,u,hu,v,hv,he⟩ := four_intervals
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₀ h₁ h₂ h₃ h₄
  exact ⟨s,hs,t,ht,u,hu,v,hv,fun z hz => (h.determinant hz).trans (he z)⟩

theorem four_roots (a b : ℕ) (hp : a+b=16) :
    ∃ c : Center, c.base=false ∧ c.start=false ∧ c.a=a ∧ c.b=b ∧ c.n=64 ∧ c.k=18 ∧
    0 < c.row 0 c.k ∧
    ∃ s ∈ Ioo (0:ℝ) 100000, ∃ t ∈ Ioo (100000:ℝ) 1000000,
    ∃ u ∈ Ioo (1000000:ℝ) 1000000000, ∃ v ∈ Ioo (1000000000:ℝ) 10000000000000,
    ∀ z : ℝ, 0 ≤ z → wordDet c z = 14400*(z-s)*(z-t)*(z-u)*(z-v) := by
  let c : Center := ⟨false,false,a,b,64,18,by omega,by decide,by decide⟩
  have h : Match64 c := ⟨rfl,rfl,hp,rfl,rfl⟩
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.four⟩
  rw [h.score,h.middle le_rfl]
  norm_num

end Patterns.Weighted.ManyRoots
