import CapTiny
import LeafSignal
import MultiMass

/-! In the smallest hub profile the two-terminal arm has signal
(2,1). Its transmission through the hub is exactly (18,4). -/
namespace Hex.Honey.World
open Finset Grow Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
set_option maxHeartbeats 1500000

theorem short_signal (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=2) : D.signal i t=⟨2,1⟩ := by
  have h := D.optimal_compact hk a i
  have m : t ∈ D.joint i := by simp [w]
  obtain ⟨B,x,c⟩ := D.branch_clip h (D.at_joint.mp m).1 (D.two_leaf hk a q)
  simp only [branch2,List.mem_singleton] at x
  subst B
  have z := D.signal_total i t
  rw [D.clip_mass h,c.max_count,tiny_cap] at z
  have l := D.signal_order m
  exact Branch.ext (show (D.signal i t).off=2 by omega) (show (D.signal i t).on=1 by omega)

theorem eight_signal (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=8) (g : D.gap i=1) :
    (D.signal i t=⟨112,16⟩ ∧ D.EightCells i) ∨
    (128 < (D.signal i t).off ∧ ¬D.EightCells i) := by
  have h := ((D.more_sizes hk a i).2.2 q).2
  have m : t ∈ D.joint i := by simp [w]
  have v := D.eight_iff hk a g q h ⟨t,m⟩
  have z := D.signal_total i t
  have b := D.signal_hot i t
  rcases D.eight_rows hk a g q h ⟨t,m⟩ with x|x
  · have l := b.trans (x.2.1 t m)
    have n := x.1
    exact .inl ⟨Branch.ext (show (D.signal i t).off=112 by omega) l,v.mp n⟩
  obtain ⟨e,l,u⟩ := x.2
  have y := u t m
  exact .inr ⟨by omega,fun c => by have := v.mpr c;omega⟩

theorem slim_hub_formula (a : Optimal D.A 6) (C : Fintype.card D.Area=3)
    (h : j ∈ D.hubs) (l : D.tag i=2) (b : D.tag r=8) :
    2080 ≤ (maxima D.A).card ∧ ((maxima D.A).card=2080 ↔ D.EightCells r) := by
  have hk : 3≤6 := by decide
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,d⟩ := D.fork_tree hk a C h (D.distinct_hub h l (by decide))
    (D.distinct_hub h b (by decide)) n
  have p := D.pos_tag l (by decide)
  have q := D.pos_tag b (by decide)
  have e := D.three_exact C x y n
  rw [D.hub_reply (D.hub_rows hk a h) x.joint y.joint d,
    D.short_signal hk a x.own p] at e
  change (maxima D.A).card=18*(D.signal r u).off+4*(D.signal r u).on at e
  rcases D.eight_signal hk a y.own q ((D.small_gap hk a n (.inl p)).2 q) with ⟨w,z⟩|⟨w,z⟩
  · rw [w] at e
    change (maxima D.A).card=2080 at e
    exact ⟨e.ge,iff_of_true e z⟩
  exact ⟨by omega,iff_of_false (by omega) z⟩

end Hex.Honey.World
