import Menu2A
import Menu3A
import Menu3B
import Menu3C
import Menu3D
import SmallResult
import HubShapes
import Alternation

/-! Exhaustive local estimates for arbitrary optimal cell sets of
zero remainder, without a proposed decomposition as input. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}

open Grow Charge
theorem six_rows (hk : 3 ≤ k) (a : Optimal D.A k) (s : D.StandardSix i)
    (p : (D.joint i).Nonempty) : D.SmallRows i ∨ D.LargeRows i := by
  obtain ⟨L,w,e⟩ := coverage3 remaining3 (D.six_optimal hk a s)
  simp only [bests3,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact Menu3A.result hk a s p e
  · exact Menu3B.result hk a s p e
  · exact Menu3C.result hk a s p e
  exact Menu3D.result hk a s p e

set_option maxHeartbeats 1400000 in
theorem hub_alignment : Congruent best2_0.toFinset hubCells.toFinset :=
  aligned_congr (g:=⟨(4,-8),1,true⟩) (by decide +kernel)

theorem hub_rows (hk : 3 ≤ k) (a : Optimal D.A k) (m : i ∈ D.hubs) : D.HubRows i := by
  obtain ⟨t,p,v⟩ := D.joint_colours hk a m true
  obtain ⟨u,q,w⟩ := D.joint_colours hk a m false
  obtain ⟨_,c,F,_,e,_⟩ := D.hub_form hk a m (D.at_joint.mp p).1 (D.at_joint.mp q).1
    (by rw [v,w];decide)
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  exact Menu2A.result (D.optimal_compact hk a i) (D.separated (by omega) l)
    (hub_alignment.trans ⟨c,F,e⟩)

structure Regular : Prop extends D.Alternates where
  small : ∀ i, i ∈ D.hubs → D.HubRows i
  big : ∀ i, i ∉ D.hubs → D.SmallRows i ∨ D.LargeRows i

theorem regular (p : 0<n) (a : Optimal D.A (4*n+3)) :
    D.Regular ∧ D.hubs.card=n ∧ Fintype.card D.Area=2*n+1 := by
  obtain ⟨l,g,b⟩ := D.regular_optimum a
  exact ⟨⟨l,fun _ m => D.hub_rows (by omega) a m,fun i m =>
    D.six_rows (by omega) a (l.six m) (D.joint_exists (by omega) i)⟩,g,b⟩

end Hex.Honey.World
