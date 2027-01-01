import GroveMirror

/-! The remaining two residue classes account for the roots that do not have an incoming arc from a ten-cell region. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

theorem trace_body (h x y z : ℕ) :
    Shores.Five.trace h x y z=(times (x+y+z)) ::ₘ (extras x y z).map (high h) := by
  have s : ∀ (a b c : ℕ), a ::ₘ b ::ₘ c ::ₘ 0=c ::ₘ b ::ₘ a ::ₘ (0:Multiset ℕ) := by
    intros
    simp only [cons_plus]
    ac_rfl
  unfold Shores.Five.trace extras
  simp only [Multiset.map_cons,Multiset.map_zero,high,times]
  exact congrArg (Multiset.cons _) (s _ _ _)

theorem Reading.delta_counts (p : Reading n x y z T U K) (b : 1≤j ∧ j≤n) :
    (Shores.Five.trace (cells n) x y z).count (times j)=(if j=x+y+z then 1 else 0) ∧
    (Shores.Five.trace (cells n) x y z).count (high (cells n) j)=(extras x y z).count j := by
  obtain ⟨d,f,g,h⟩ := p.params
  have pos (a) (l : a ∈ extras x y z) : 1≤a ∧ a≤n := by
    simp only [extras,Multiset.mem_cons,Multiset.notMem_zero,or_false] at l
    omega
  have a : ((extras x y z).map (high (cells n))).count (times j)=0 := by
    apply mark_skip
    intro u m
    have := pos u m
    unfold high times cells
    omega
  have v : ((extras x y z).map (high (cells n))).count (high (cells n) j)=
      (extras x y z).count j := by
    apply mark_hit
    intro u m
    have := pos u m
    unfold high times cells
    omega
  rw [trace_body,Multiset.count_cons,Multiset.count_cons,a,v]
  simp only [high,times,cells]
  split_ifs <;> omega

theorem Reading.balance (p : Reading n x y z T U K) (b : 1≤j ∧ j≤n) :
    (slots x y z U K).count j+(extras x y z).count j=U.count j+
      (if j=x+y+z then 1 else 0) := by
  have r := band_steps p.range_ok
  obtain ⟨t,u⟩ := p.delta_counts b
  have m := p.signed (times j) (by unfold times;omega)
    (by unfold times cells;omega)
  rw [p.marked,← show high (cells n) j=cells n-times j from rfl,
    r.time b,r.reverse_time b,t,u] at m
  exact m

theorem Reading.parents (p : Reading n x y z T U K) (b : 1≤j ∧ j≤n) :
    U.count j=(roots x y z+children K).count j := by
  have s := p.balance b
  have v : j≠0 := by omega
  have w : 0≠j := Ne.symm v
  simp only [slots,heap,roots,children,Multiset.count_add,Multiset.count_cons,
    Multiset.count_zero,Multiset.count_replicate,Multiset.count_filter,
    if_pos v,if_neg v,if_neg w] at s ⊢
  omega

end Forests
end Hex.Honey
