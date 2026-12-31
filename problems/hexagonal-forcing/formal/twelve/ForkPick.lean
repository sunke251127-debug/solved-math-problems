import ForkSpokes

/-! Identify both ordinary leaves and the long spoke at the unique trivalent six-port area. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure ForkAt (r : D.Area) where
  long : D.Gate
  left : D.Gate
  right : D.Gate
  west : D.Area
  east : D.Area
  leg : D.Leg r long 0 D.StandardSix
  westEdge : D.JoinAt r west left
  eastEdge : D.JoinAt r east right
  westSix : D.StandardSix west
  eastSix : D.StandardSix east
  leftZero : left ∈ D.zeroPorts r
  rightZero : right ∈ D.zeroPorts r
  lt : long≠left
  rt : long≠right
  split : left≠right

theorem fork_ports (a : Optimal D.A 12) (m : D.Tree12 r .fork6) :
    Nonempty (D.ForkAt r) := by
  have h : (D.figures r).q=6 := (congrArg Prod.fst m.code).symm
  have f : (D.joint r).card=3 := (congrArg Prod.snd m.code).symm
  have z := D.root_degrees (n:=2) (by decide) a m.gap
  dsimp only at z
  have l : (D.zeroPorts r).card=2 := by rw [← D.downstream_card];omega
  obtain ⟨t,u,n,y⟩ := card_eq_two.mp l
  have p : t ∈ D.zeroPorts r := by rw [y];simp
  have q : u ∈ D.zeroPorts r := by rw [y];simp
  obtain ⟨v,x,b⟩ := exists_mem_notMem_of_card_lt_card (show
    (D.zeroPorts r).card < (D.joint r).card by omega)
  obtain ⟨w⟩ := m.fork_leg a x b
  obtain ⟨i,i₀,i₁⟩ := m.fork_edge a p
  obtain ⟨j,j₀,j₁⟩ := m.fork_edge a q
  exact ⟨⟨v,t,u,i,j,w,i₀,j₀,i₁,j₁,p,q,
    fun h => b (h.symm ▸ p),fun h => b (h.symm ▸ q),n⟩⟩

theorem fork_size (a : Optimal D.A 12) (m : D.Tree12 r .fork6) :
    D.target r=2 ∧ (D.clip r).card=22 ∧ (D.figures r).q=6 ∧ (D.figures r).D=0 := by
  have h : (D.figures r).q=6 := (congrArg Prod.fst m.code).symm
  have f := (D.one_root (n:=2) (by decide) a m.gap).2.2.2.2.1
  refine ⟨?_,(D.clip_counts (by decide) a r).2.2.2 h,h,f⟩
  have g := m.gap
  unfold gap at g
  omega

end Hex.Honey.World
