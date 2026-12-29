import TwelveSix
import TwelveEight

/-! Complete combinatorial classification of the incidence tree at parameter twelve. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

theorem tree_of_twelve (a : Optimal D.A 12) (g : D.gap r=1) :
    ∃ c, D.Tree12 r c := by
  obtain ⟨s,w,_,d,_,e⟩ := D.one_root (n:=2) (by decide) a g
  have p : 1<Fintype.card D.Area := by omega
  have z := D.downstream_card r
  have h : 2*(D.hubSet r).card+(D.zeroPorts r).card=4 :=
    (D.root_profile (n:=2) (by decide) a g).1
  have f : 2*(D.sinkSet r).card=4+(D.zeroPorts r).card :=
    (D.root_profile (n:=2) (by decide) a g).2.1
  rcases e with q|q|q
  · have t := D.joint_degree r
    have v : D.downstream r=D.sinkSet r := eq_of_subset_of_card_le s.root_out (by omega)
    obtain ⟨b,c,x,y,_,_,_,_,_,_,l⟩ := card_eq_four.mp (show (D.sinkSet r).card=4 by omega)
    refine ⟨.star4,g,s,w,?_,b,c,x,y,card_eq_zero.mp (by omega),l,v.trans l⟩
    rw [q,show (D.joint r).card=4 by omega]
    rfl
  · rcases s.six_options p (by omega) (by omega) (by omega) with ⟨u,m⟩|⟨u,m⟩
    · exact ⟨.path6,g,s,w,by rw [q,u];rfl,m⟩
    exact ⟨.fork6,g,s,w,by rw [q,u];rfl,m⟩
  rcases s.eight_options p (by omega) (by omega) (card_eq_zero.mp (by omega))
    with ⟨u,m⟩|⟨u,m⟩
  · exact ⟨.end8,g,s,w,by rw [q,u];rfl,m⟩
  exact ⟨.middle8,g,s,w,by rw [q,u];rfl,m⟩

theorem unique_tree_twelve (a : Optimal D.A 12) :
    ∃! p : D.Area × Kind12, D.Tree12 p.1 p.2 := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=2) a
  obtain ⟨c,h⟩ := D.tree_of_twelve a g
  refine ⟨(r,c),h,?_⟩
  rintro ⟨i,b⟩ m
  obtain ⟨x,y⟩ := Tree12.unique a m h
  exact Prod.ext x y

end Hex.Honey.World
