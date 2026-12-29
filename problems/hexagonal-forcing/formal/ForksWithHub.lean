import Order6H
import Order6J
import TwinMarks
import OrderedMarks

/-! The two sorts of hub have identical geometry at the centre.
The first branch distinguishes the two orders of the leaves. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


theorem fork_28 (a : Optimal D.A 6) (s : D.HubOrder 2 8) : Within sixH D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,r,i,h,q,b⟩ := s
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,z⟩ := D.fork_tree hk a c h (D.distinct_hub h b (by decide))
    (D.distinct_hub h q (by decide)) n
  have ne : t ≠ u := by rintro rfl;exact z rfl
  obtain ⟨p,_,F,v,e,l,m⟩ := D.hub_form hk a h x.parent y.parent z
  have q₂ := D.pos_tag q (by decide)
  have q₈ := D.pos_tag b (by decide)
  have h₈ := (D.more_sizes hk a i).2.2 q₈
  have g := (D.small_gap hk a n.symm (.inl q₂)).2 q₈
  have w := D.join_whole hk a x y ne (by
    rw [(D.clip_counts hk a j).2.1 h,h₈.1,(D.clip_counts hk a r).1 q₂,formula]
    decide)
  exact D.fork_in_frame (D.trim_optimal hk a t) (D.trim_optimal hk a u) x y ne w
    (D.eight_leaf hk a g q₈ h₈.2 (by simp [x.own])) (D.two_leaf hk a q₂)
    addP8_checked add2_checked e l m (sixH_joins p v)

theorem fork_46 (a : Optimal D.A 6) (s : D.HubOrder 4 6) : Within sixJ D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,r,h,q,b⟩ := s
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,z⟩ := D.fork_tree hk a c h (D.distinct_hub h q (by decide))
    (D.distinct_hub h b (by decide)) n
  have ne : t ≠ u := by rintro rfl;exact z rfl
  obtain ⟨p,_,F,v,e,l,m⟩ := D.hub_form hk a h x.parent y.parent z
  have q₆ := D.pos_tag b (by decide)
  have w := D.join_whole hk a x y ne (by
    rw [(D.clip_counts hk a j).2.1 h,((D.more_sizes hk a i).1 q).1,
      (D.clip_counts hk a r).2.2.2 q₆,formula]
    decide)
  exact D.fork_in_frame (D.trim_optimal hk a t) (D.trim_optimal hk a u) x y ne w
    (D.four_branch hk a x.own q) (six_leaf D hk a y.own q₆)
    add4_checked add6_checked e l m (sixJ_joins p v)

end Hex.Honey.World
