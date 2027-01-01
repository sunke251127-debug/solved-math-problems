import RadialGarden

/-! A measurement certificate refers to the geometric side sets and works for every choice of perfect matching. Counts use the shifted lengths, with two added back when querying the cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {T : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h : ℕ}

def query (m : ℕ) (T : Multiset ℕ) := (T.map (2+·)).count m

structure Report (A : Finset Pt) (k : ℕ)
    (T : Multiset ℕ) (F : Multiset (Multiset ℕ)) : Prop where
  low : 3≤k
  opt : Optimal A k
  sizes : ∀ m, value A [] (unitHit m)=query m T
  groups : ∀ r, value A [] (three r)=F.count r

theorem Report.good (c : Report A k T F) : Good A := ⟨_,c.low,c.opt⟩

theorem Report.sides (c : Report A k T F) (m : ℕ) :
    (Shores.read A m).card=query m T := (unit_read c.good m).symm.trans (c.sizes m)

theorem Report.grouped (c : Report D.A k T F) : D.forkSizes=F := by
  apply Multiset.ext.mpr
  intro r
  rw [← value_forks c.low c.opt,c.groups]

theorem Report.witness (c : Report A k T F) :
    ∃ D : World, D.A=A ∧ Optimal D.A k ∧ D.forkSizes=F := by
  obtain ⟨D,rfl,_⟩ := c.good.world
  exact ⟨D,rfl,c.opt,c.grouped⟩

theorem query_add (m : ℕ) (V W : Multiset ℕ) :
    query m (V+W)=query m V+query m W := by
  rw [query,Multiset.map_add,Multiset.count_add];rfl

theorem query_private (m b : ℕ) :
    query m (Multiset.replicate b 0)=b*unitHit m {2} := by
  induction b with
  | zero => simp [query]
  | succ b ih =>
    rw [Multiset.replicate_succ,show (0 : ℕ) ::ₘ Multiset.replicate b 0=
      ({0} : Multiset ℕ)+Multiset.replicate b 0 by rfl,query_add,ih,Nat.succ_mul,add_comm]
    rfl

theorem query_pair (m a b : ℕ) :
    query m {a,b}=unitHit m {2+a,2+b} := rfl

theorem query_triple (m a b c : ℕ) :
    query m {a,b,c}=unitHit m {2+a,2+b,2+c} := rfl

theorem silent_single (r : Multiset ℕ) (a : ℕ) : three r {a}=0 := by simp [three]

theorem silent_pair (r : Multiset ℕ) (a b : ℕ) : three r {a,b}=0 := by simp [three]

theorem raw_triple (r : Multiset ℕ) (a b c : ℕ) :
    three r {2+a,2+b,2+c} = if r={a,b,c} then 1 else 0 := by
  have f : center {2+a,2+b,2+c}={a,b,c} := by
    change ({2+a-2,2+b-2,2+c-2} : Multiset ℕ)=_
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  rw [three,f,if_pos (by simp)]

end Radial
end Hex.Honey
