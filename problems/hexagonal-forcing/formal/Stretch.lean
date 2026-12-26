import ReflectSize
import Inlet
namespace Hex.Honey.Reflect
open Cases13 Finset
attribute [local instance 2500] Hex.Table.bounded
variable {P : Patch} {k l h r : ℕ}

open Cases
set_option maxHeartbeats 1500000

structure Outgoing (P : Patch) (h k l : ℕ) : Prop where
  size : Sized P h
  pm : Perfect P
  seam : P.M 0 0
  bound : ∀ a, P.C a → safe a
  low : Need P k
  white : WhiteFixed P l 0 0

def small (P : Patch) := ∀ p, P.C p → p.1+p.2 ≤ 1

theorem outgoing (a : Ready P h k 0) (u : small P) : Outgoing P h k k := by
  refine ⟨a.disk.flat,a.perfect,a.paired,fun p m => ⟨u p m,fun _ => a.last.2 p m⟩,
    a.beginning.low,?_⟩
  intro S sz
  obtain ⟨g,m,s,⟨v,y,n⟩,w,_⟩ := a.need _ (legal_const P false) S sz
  have z : g (B 0)=false := Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (w h)
  exact ⟨g,m,s,⟨v,y,Bool.eq_true_of_not_eq_false n⟩,z,z⟩

theorem short_bases (hr : r<4) : ∃ P, Ready P (22+9*r) (3+r) 0 ∧ small P := by
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · refine ⟨_,start3,?_⟩
    have ck : ∀ i, (t3.cell i).1+(t3.cell i).2 ≤ 1 := by decide +kernel
    rintro _ ⟨i,rfl⟩
    exact ck i
  · refine ⟨_,start4,?_⟩
    have ck : ∀ i, (t4.cell i).1+(t4.cell i).2 ≤ 1 := by decide +kernel
    rintro _ ⟨i,rfl⟩
    exact ck i
  · refine ⟨_,start5,?_⟩
    have ck : ∀ i, (t5.cell i).1+(t5.cell i).2 ≤ 1 := by decide +kernel
    rintro _ ⟨i,rfl⟩
    exact ck i
  · refine ⟨_,start6,?_⟩
    have ck : ∀ i, (t6.cell i).1+(t6.cell i).2 ≤ 1 := by decide +kernel
    rintro _ ⟨i,rfl⟩
    exact ck i

theorem short_repeat (a : Ready P h k 0) (u : small P) (n : ℕ) :
    ∃ U, Ready U (h+35*n) (k+4*n) 0 ∧ small U := by
  induction n with
  | zero => exact ⟨P,by simpa using a,u⟩
  | succ n ih =>
    obtain ⟨U,p,g⟩ := ih
    rw [show h+35*(n+1)=h+35*n+35 by omega,show k+4*(n+1)=k+4*n+4 by omega]
    refine ⟨_,p.step more,?_⟩
    have cert : ∀ i, (t35.cell i).1+(t35.cell i).2 ≤ 12 := by decide +kernel
    intro x y
    have t : (x- -(13,-2) : Pt).1+(x- -(13,-2) : Pt).2 ≤ 12 := by
      rcases y with l|⟨i,eq⟩
      · exact (g _ l).trans (by decide)
      · rw [← eq]
        exact cert i
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at t
    omega

theorem initial (hk : 2 ≤ k) : ∃ P, Outgoing P (sizeFormula k) k k := by
  by_cases small : k=2
  · subst k
    refine ⟨_,thirteen.disk.flat,thirteen.pm,seam13,end_safe,thirteen.low,?_⟩
    intro S sz
    obtain ⟨g,m,s,d,_,t⟩ := holds_two S sz
    exact ⟨g,m,s,d,t,t⟩
  let n := (k-3)/4
  let r := (k-3)%4
  have hr : r<4 := Nat.mod_lt _ (by decide)
  obtain ⟨Q,b,s⟩ := short_bases hr
  obtain ⟨P,d,u⟩ := short_repeat b s n
  have f := ceil_formula (show 3 ≤ k by omega)
  have e : 22+9*r+35*n=sizeFormula k := by unfold n r;omega
  have l : 3+r+4*n=k := by unfold n r;omega
  rw [e,l] at d
  exact ⟨P,outgoing d u⟩

theorem Outgoing.next (a : Outgoing P h k l) :
    Outgoing (paste (rev (-2) P) t2.patch) (h+13) (k+1) (l+2) := by
  have z := fits a.seam a.bound
  have p := rev_perfect (-2) a.pm
  refine ⟨z.size p thirteen.pm (rev_size (-2) a.size) thirteen.disk.flat,
    z.perfect p thirteen.pm,.inr seam13,?_,?_,
    z.white p thirteen.pm (rev_white (-2) a.white) holds_two seam13⟩
  · rintro v (m|m)
    · have t : (tr 2 v).1+(tr 2 v).2 ≤ 1 := (a.bound _ m).1
      simp only [tr] at t
      unfold safe
      omega
    · exact end_safe _ m
  · rw [show k+1=k+2-1 by omega]
    exact z.need p thirteen.pm (rev_need (-2) a.low) thirteen.low

theorem outgoing_chain (hk : 2 ≤ k) (d : ℕ) :
    ∃ P, Outgoing P (sizeFormula k+13*d) (k+d) (k+2*d) := by
  induction d with
  | zero => simpa using initial hk
  | succ d ih =>
    obtain ⟨P,p⟩ := ih
    rw [show sizeFormula k+13*(d+1)=sizeFormula k+13*d+13 by omega,
        show k+(d+1)=k+d+1 by omega,show k+2*(d+1)=k+2*d+2 by omega]
    exact ⟨_,p.next⟩
end Hex.Honey.Reflect
