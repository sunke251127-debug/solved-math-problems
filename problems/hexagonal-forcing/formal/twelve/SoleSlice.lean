import SolePrice

/-! Turn an arbitrary trivalent gate into a short arithmetic record, keeping the extremal 22-cell exception. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

structure Slice (h r a b c : ℕ) : Prop where
  lower : 2≤r
  upper : r≤3
  size : h%35=22+9*r-35
  sum : a+b+c=h+h
  first : a<h
  second : b+13≤h
  third : c+13≤h
  stamp0 : r=2 → (8*a)%35=0
  stamp1 : (8*a)%35≤2
  stamp2 : 4≤(8*b)%35 ∧ (8*b)%35≤2*r+1
  stamp3 : 4≤(8*c)%35 ∧ (8*c)%35≤2*r+1
  avoid : (8*a)%35=2 → (8*b)%35=6 → (8*c)%35=6 → b+22≠h ∨ c+22≠h

theorem slice_residue {h : ℕ} (d : 3≤k) (m : 2≤(k-3)%4)
    (a : h=(35*k-14)/4) : h%35=22+9*((k-3)%4)-35 := by
  rcases (show (k-3)%4=2 ∨ (k-3)%4=3 by omega) with g|g
  · have e : h=35*((k-3)/4)+40 := by omega
    rw [e,g]
    omega
  have e : h=35*((k-3)/4)+49 := by omega
  rw [e,g]
  omega

theorem slice_data (d : 3≤k) (o : Optimal D.A k) (v : t ∈ D.forks 3) :
    ∃ a b c, D.widths t={a,b,c} ∧ Slice D.A.card ((k-3)%4) a b c := by
  obtain ⟨r,p,m⟩ := D.ternary_root d o v
  have h := D.at_area.mpr (D.at_joint.mp m).1
  have e : ((D.adjacentAreas t).erase r).card=2 := by
    rw [card_erase_of_mem h,D.area_card,(D.at_fork 3).mp v]
  obtain ⟨i,j,n,c⟩ := card_eq_two.mp e
  have b := mem_erase.mp (show i ∈ (D.adjacentAreas t).erase r by rw [c];simp)
  have g := mem_erase.mp (show j ∈ (D.adjacentAreas t).erase r by rw [c];simp)
  have eq : D.adjacentAreas t={r,i,j} := by rw [← c,insert_erase h]
  have w : D.widths t={D.breadth t r,D.breadth t i,D.breadth t j} := by
    rw [widths,eq]
    simp only [insert_val_of_notMem (show r ∉ ({i,j} : Finset D.Area) by simp [Ne.symm b.1,Ne.symm g.1]),
      insert_val_of_notMem (show i ∉ ({j} : Finset D.Area) by simp [n]),singleton_val,Multiset.map_cons]
    rfl
  obtain ⟨z,f,q⟩ := D.root_stamp d o p v h
  obtain ⟨x,y,u⟩ := D.side_stamp d o p h b.1 b.2
  obtain ⟨l,a,s⟩ := D.side_stamp d o p h g.1 g.2
  have min := (D.root_cost d o p).1.trans (D.root_cost d o p).2
  refine ⟨_,_,_,w,⟨min,by omega,?_,?_,(D.breadth_range d o h).1,
    (D.outside_minimum d o p b.1 h b.2).1,(D.outside_minimum d o p g.1 h g.2).1,
    z,f,⟨x,y⟩,⟨l,a⟩,?_⟩⟩
  · exact slice_residue d min (o.2.2.2.trans (main_result.2.2 _ d).1)
  · have t₀ := (D.widths_triple d o v).total
    rw [w] at t₀
    simpa [Nat.add_assoc] using t₀
  intro a₀ b₀ c₀
  by_cases e₁ : D.breadth t i+22=D.A.card
  · refine .inr fun e₂ => ?_
    have low : Lower (OrderStates D.le) k := o.2.2.1 ▸ D.firm (witness_iff D.A)
    have z₀ := D.terminal_debit d low (D.clean_min o.2.2.1 o.2.2.2).2.1 t
    rw [eq,sum_insert (show r ∉ ({i,j} : Finset D.Area) by simp [Ne.symm b.1,Ne.symm g.1]),
      sum_pair n,q a₀,u e₁ b₀,s e₂ c₀,(D.at_fork 3).mp v] at z₀
    omega
  exact .inl e₁

end World
end Hex.Honey
