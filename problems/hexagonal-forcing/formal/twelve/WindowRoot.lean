import WindowClip
import FiveClasses
import RootTables

/-! A 31-cell minimum with surjective restriction is exactly the exceptional eight-port clip at all orders divisible by four. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

variable {E : World}

theorem large_clip (m : 0<n) (a : Optimal D.A (4*n+4))
    (l : 31≤(D.clip i).card) :
    D.gap i=1 ∧ (D.figures i).q=8 ∧ (D.clip i).card=31 := by
  obtain ⟨r,g,_⟩ := D.unique_gap a
  obtain ⟨s,_,_,_,b,y⟩ := D.one_root m a g
  have h : 3≤4*n+4 := by omega
  have f := D.region_list h a.2.2.1 a.2.2.2 i
  have c := (D.clip_card (D.optimal_compact h a i)).2
  unfold Region.listed at f
  by_cases u : i=r
  · subst i
    exact ⟨g,by omega,by omega⟩
  by_cases t : i ∈ D.hubs
  · have := (D.atHub.mp t).1
    omega
  have := (s.six u t).1
  omega

theorem window_root (m : 0<n) (a : Optimal D.A (4*n+4)) (b : Optimal E.A 4)
    (z : StateWindow E.patch D.patch) :
    ∃ i : D.Area, D.gap i=1 ∧ (D.figures i).q=8 ∧ E.A=D.clip i := by
  obtain ⟨i,s⟩ := E.sub_optimum z b (by decide) le_rfl
  have f : E.A.card=31 := b.2.2.2.trans (by rw [formula];decide)
  have l := card_le_card s
  obtain ⟨g,q,h⟩ := D.large_clip m a (f.symm.le.trans l)
  exact ⟨i,g,q,eq_of_subset_of_card_le s (by omega)⟩

end Hex.Honey.World
