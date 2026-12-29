import TrineArms

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

def DoubleTrineType (r : D.Area) (k q n m : ℕ) :=
  (D.figures r).q=q ∧ D.hubs.card=(k-3)/4+m ∧
  (∀ t ∈ D.forks 3, (D.forkHubs t).card=n ∧ D.valence r t=(n:ℤ)-1)

theorem double_profile (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 0<(D.figures r).D) (h : 2≤(D.forks 3).card) :
    14≤k ∧ k%4=2 ∧ (D.forks 3).card=2 ∧ D.losses=∅ ∧
    (D.figures r).D=2 ∧ D.fee r=3 ∧ Fintype.card D.Area=2*((k-3)/4)+3 ∧
    (∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i) ∧
    (D.DoubleTrineType r k 2 1 0 ∨ (18≤k ∧ D.DoubleTrineType r k 4 2 1)) := by
  have w := D.fork_bound T hk a p
  obtain ⟨q,x,y,z⟩ := w.2 h
  have eq := D.trine_populations hk a p
  have n := D.two_forks_min hk a h
  have l : D.losses=∅ := by
    by_contra g
    obtain ⟨⟨i,t⟩,d⟩ := nonempty_iff_ne_empty.mpr g
    have := (D.loss_hub T hk a p d).2.1
    omega
  have b : D.fee r=(k-3)%4 := by omega
  refine ⟨n.1,by omega,by omega,l,x,y,by omega,fun _ m => D.trine_plain hk a p b m,?_⟩
  have g := D.trine_census hk a p
  have v := D.fee_cast hk a r
  rcases q with q|q
  · left
    refine ⟨q,by omega,fun t m => ?_⟩
    have j := D.hub_tally hk a p b m
    have u := D.pair_value hk a q (D.at_area.mpr (D.at_joint.mp (D.root_near hk a p m)).1)
    unfold gap at v
    omega
  have f (t) (m : t ∈ D.forks 3) : (D.forkHubs t).card=2 ∧ D.valence r t=1 := by
    have j := D.hub_tally hk a p b m
    have w := D.root_near hk a p m
    have u := D.debit_subset hk a (singleton_subset_iff.mpr w)
    rw [sum_singleton,debit,demand] at u
    have t' := D.valence_le hk (a.2.2.1 ▸ D.firm (witness_iff D.A))
      (D.clean_min a.2.2.1 a.2.2.2).2.1 (D.at_area.mpr (D.at_joint.mp w).1)
    omega
  have e := D.arms_count hk a p h (n:=2) (fun t m => (f t m).1)
  exact .inr ⟨by omega,q,by omega,fun t m => by have := f t m;omega⟩

theorem two_first_form (T : TrineTables) (a : Optimal D.A 14) (h : 2≤(D.forks 3).card) :
    ∃ r, D.DoubleTrineType r 14 2 1 0 ∧ (D.figures r).D=2 ∧
      Fintype.card D.Area=7 ∧ D.losses=∅ ∧
      ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i := by
  obtain ⟨t,m⟩ := card_pos.mp (show 0<(D.forks 3).card by omega)
  obtain ⟨r,p,_⟩ := D.ternary_root (by decide) a m
  obtain ⟨_,_,_,l,d,_,c,v,q⟩ := D.double_profile T (by decide) a p h
  exact ⟨r,q.resolve_right (fun w => by have := w.1;omega),d,c,l,v⟩

end Hex.Honey.World
