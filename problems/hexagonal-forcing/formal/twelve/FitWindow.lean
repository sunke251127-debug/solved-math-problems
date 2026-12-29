import AvoidSlot

/-! At all nontrivial orders divisible by four the only possible obstruction to an exact 22-cell clip would be containment in a four-minimum. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ} {E : World}
theorem over_three (m : 0<n) (a : Optimal D.A (4*n+4))
    (l : 22<(D.clip i).card) : Optimal (D.clip i) 4 := by
  obtain ⟨r,g,_⟩ := D.unique_gap a
  obtain ⟨s,_,_,_,b,y⟩ := D.one_root m a g
  have h : 3≤4*n+4 := by omega
  have f := D.region_list h a.2.2.1 a.2.2.2 i
  have c := (D.clip_card (D.optimal_compact h a i)).2
  unfold Region.listed at f
  by_cases u : i=r
  · subst i
    exact (D.optimal_eight h a g (by omega) b).2
  by_cases t : i ∈ D.hubs
  · have := (D.atHub.mp t).1
    omega
  have := (s.six u t).1
  omega

theorem exact_three (m : 0<n) (a : Optimal D.A (4*n+4)) (b : Optimal E.A 3)
    (z : StateWindow E.patch D.patch)
    (r : ∀ A B, Optimal A 3 → Optimal B 4 → ¬A ⊆ B) :
    ∃ i : D.Area, D.clip i=E.A := by
  obtain ⟨i,s⟩ := E.sub_optimum z b (by decide) (by decide)
  have f : E.A.card=22 := b.2.2.2.trans (by rw [formula];decide)
  refine ⟨i,(eq_of_subset_of_card_le s ?_).symm⟩
  by_contra y
  exact r _ _ b (D.over_three m a (by omega)) s

end Hex.Honey.World
