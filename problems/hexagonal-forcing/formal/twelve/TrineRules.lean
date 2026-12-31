import TrineThreshold
import TrinePanel
import TrineSmall

/-! Exhaustive conditions for the number of three-way contacts, the
number of negative incidences, and the valency of the central region. -/
namespace Hex.Honey

def JunctionRule (k v n q : ℕ) : Prop :=
  (v=0 ∧ n=0 ∧ q=0) ∨
  (v=1 ∧ n=0 ∧ k%4=1 ∧ ((q=2 ∧ 9≤k) ∨ (q=5 ∧ 13≤k))) ∨
  (v=1 ∧ k%4=2 ∧
    (((q=2 ∧ 10≤k) ∨ (q=5 ∧ 14≤k)) ∧ n≤1 ∨ ((q=4 ∨ q=7) ∧ 10≤k ∧ n=0))) ∨
  (v=2 ∧ n=0 ∧ k%4=2 ∧ ((q=2 ∧ 14≤k) ∨ (q=4 ∧ 18≤k)))

namespace World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {r : D.Area} {t : D.Gate} {k v n q : ℕ}

theorem no_trine_mode (hk : 1≤k) (a : Optimal D.A k) (z : D.forks 3=∅) :
    D.JunctionMode 0 0 0 := by
  refine ⟨by rw [z,card_empty],?_,.inl ⟨rfl,rfl⟩⟩
  by_cases h : k≤2
  · rw [(D.low_forks a hk h).2,card_empty]
  apply Nat.eq_zero_of_not_pos
  intro u
  obtain ⟨⟨i,t⟩,m⟩ := card_pos.mp u
  have c := (D.loss_arity (by omega) a m).1
  rw [z] at c
  exact notMem_empty _ c

theorem has_mode (hk : 1≤k) (a : Optimal D.A k) :
    ∃ q, D.JunctionMode (D.forks 3).card D.losses.card q := by
  by_cases z : D.forks 3=∅
  · have y := D.no_trine_mode hk a z
    exact ⟨0,by rw [y.1,y.2.1];exact y⟩
  have h : 3≤k := le_of_not_gt (fun n => z (D.low_forks a hk (by omega)).1)
  obtain ⟨t,m⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨r,p,_⟩ := D.ternary_root h a m
  exact ⟨_,rfl,rfl,.inr ⟨card_pos.mpr ⟨t,m⟩,r,p,rfl⟩⟩

theorem unique_mode (hk : 1≤k) (a : Optimal D.A k) (e : D.JunctionMode v n q)
    {v' n' q' : ℕ} (f : D.JunctionMode v' n' q') : v=v' ∧ n=n' ∧ q=q' := by
  refine ⟨e.1.symm.trans f.1,e.2.1.symm.trans f.2.1,?_⟩
  obtain ⟨c,_,x⟩ := e
  obtain ⟨d,_,y⟩ := f
  rcases x with x|⟨w,r,p,h⟩ <;> rcases y with y|⟨l,s,t,g⟩
  · omega
  · omega
  · omega
  have b : 3≤k := by
    by_contra! u
    rw [(D.low_forks a hk (by omega)).1,card_empty] at c
    omega
  have z := D.positive_unique b a p t
  subst s
  exact h.symm.trans g

theorem residue_two_single (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (m : t ∈ D.forks 3) (e : k%4=2) :
    (((D.figures r).q=2 ∧ 10≤k) ∨ ((D.figures r).q=5 ∧ 14≤k)) ∧ D.losses.card≤1 ∨
      ((D.figures r).q=4 ∨ (D.figures r).q=7) ∧ 10≤k ∧ D.losses.card=0 := by
  have x := D.fork_min hk a ⟨_,m⟩
  have u := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at u
  have l := (D.negative_once hk a).1
  by_cases q : (D.figures r).q=2
  · exact .inl ⟨.inl ⟨q,by omega⟩,l⟩
  by_cases b : (D.figures r).q=5
  · exact .inl ⟨.inr ⟨b,D.light_fifth_min T hk a p b e m⟩,l⟩
  refine .inr ⟨by omega,by omega,Nat.eq_zero_of_not_pos ?_⟩
  intro n
  obtain ⟨⟨i,t⟩,d⟩ := card_pos.mp n
  have := (D.loss_hub T hk a p d).2.2.2.2.1
  omega

theorem mode_necessary (T : TrineTables) (hk : 1≤k) (a : Optimal D.A k)
    (w : D.JunctionMode v n q) : JunctionRule k v n q := by
  obtain ⟨e,l,u⟩ := w
  subst v n
  rcases u with ⟨z,g⟩|⟨z,r,p,rfl⟩
  · exact .inl ⟨z,(D.no_trine_mode hk a (card_eq_zero.mp z)).2.1,g⟩
  have h : 3≤k := by
    by_contra! b
    rw [(D.low_forks a hk (by omega)).1,card_empty] at z
    omega
  obtain ⟨t,m⟩ := card_pos.mp z
  have x := D.fork_min h a ⟨_,m⟩
  right
  by_cases j : 2≤(D.forks 3).card
  · obtain ⟨u,b,c,d,_,_,_,_,s⟩ := D.double_profile T h a p j
    refine .inr (.inr ⟨c,by rw [d,card_empty],b,?_⟩)
    rcases s with i|i
    · exact .inl ⟨i.1,u⟩
    exact .inr ⟨i.2.1,i.1⟩
  rcases x.2 with b|b
  · obtain ⟨w,_,d,_,_,_,_,v⟩ := D.residue_one_profile T h a p b m
    refine .inl ⟨by omega,by rw [d,card_empty],b,?_⟩
    rcases v with i|i
    · exact .inl ⟨i.1,w⟩
    exact .inr ⟨i.2.1,i.1⟩
  exact .inr (.inl ⟨by omega,b,D.residue_two_single T h a p m b⟩)

end World
end Hex.Honey
