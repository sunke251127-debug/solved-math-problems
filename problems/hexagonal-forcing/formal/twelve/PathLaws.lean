import PathRestrict

/-! The minimax and mean optima can be attained simultaneously. A lower bound on the worst case has an asymmetric witness in the original geometric class. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

variable {L R : List ℕ} {t : Plan} {w : ℕ}

structure Optimum (L R : List ℕ) (w : ℕ) : Prop where
  attain : ∃ t, Identifies L t ∧ (∀ A, Optimal A 10 → (t.run (readout L A)).2≤5) ∧
    t.cost (series L) cases32=w
  lower : ∀ t, Identifies L t → ∃ A, Optimal A 10 ∧ Asymmetric A ∧
    5≤(t.run (readout L A)).2
  sum : ∀ t, Identifies L t → w≤t.cost (series L) cases32 ∧
    (t.cost (series L) cases32=w → t.first=some 64)
  possible : ∀ m, Starts L m ↔ m ∈ R

theorem Guarantee.hard (g : Guarantee (series L) R 5 w) (c : Identifies L t) :
    ∃ A, Optimal A 10 ∧ Asymmetric A ∧ 5≤(t.run (readout L A)).2 := by
  by_contra! s
  have b : t.Bounded (series L) cases32 4 := by
    intro i p
    obtain ⟨A,u,h⟩ := realized p
    rw [← on_shape h p]
    exact Nat.le_of_lt_succ (s _ h.1 u)
  have z := (g.force t _ (identifies_iff.mp c) b).1
  omega

theorem optimal {K : List ℕ} (g : Guarantee (series L) R 5 w)
    (y : Achieves L 64 t) (u : t.cost (series L) cases32=w)
    (i : ∀ m ∈ R, m ∉ L → m ∈ K) (p : ∀ m ∈ K, Starts L m) :
    Optimum L K w := by
  refine ⟨⟨t,identifies_iff.mpr y.2.2.1,time_iff.mp y.2.2.2,u⟩,fun _ => g.hard,
    fun _ c => g.mean (identifies_iff.mp c),?_⟩
  exact fun m => ⟨fun h => i m (g.only h).1 (g.only h).2,p _⟩

end Books.Sections.Policy

end Hex.Honey
