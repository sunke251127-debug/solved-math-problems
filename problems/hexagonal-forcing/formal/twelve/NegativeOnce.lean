import TernaryGate

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem root_demand (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D) :
    D.demand r≤2*(D.fee r:ℤ)-3 := by
  have f := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at f
  rw [demand,D.fee_cast hk a]
  omega

theorem debit_subset (hk : 3≤k) (a : Optimal D.A k)
    {S : Finset D.Gate} (m : S ⊆ D.joint i) :
    ∑ t ∈ S, D.debit i t ≤ D.demand i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  rw [← D.shared_debit hk l z]
  exact sum_le_sum_of_subset_of_nonneg m
    (fun _ b _ => (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)).1)

theorem fee_pair (hk : 3≤k) (a : Optimal D.A k) (n : i≠r) (m : j≠r) (w : i≠j) :
    D.fee i+D.fee j+D.fee r ≤ (k-3)%4 := by
  have b : ({i,j} : Finset D.Area) ⊆ univ.erase r :=
    insert_subset (mem_erase.mpr ⟨n,mem_univ _⟩) (singleton_subset_iff.mpr
      (mem_erase.mpr ⟨m,mem_univ _⟩))
  have u := sum_le_sum_of_subset_of_nonneg (f:=D.fee) b (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair w] at u
  have := D.fee_rest hk a r
  omega

theorem loss_fee (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (b : (i,t) ∈ D.losses) :
    (k-3)%4=3 ∧ ((i=r ∧ D.fee r=3) ∨ (i≠r ∧ D.fee r=2 ∧ D.fee i=1)) := by
  obtain ⟨_,x,y⟩ := D.loss_arity hk a b
  have g := D.root_cost hk a p
  by_cases n : i=r
  · subst i
    have f := D.root_demand hk a p
    have v := D.debit_subset hk a (singleton_subset_iff.mpr y)
    rw [sum_singleton,debit,x] at v
    exact ⟨by omega,.inl ⟨rfl,by omega⟩⟩
  have e := D.fee_cast hk a r
  have v := D.negative_facts hk a (D.large_fee hk a (by omega : 2≤D.gap r) n) y
    (D.loss_iff.mp b).2
  have u := single_le_sum (f:=D.fee) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨n,mem_univ i⟩)
  have := D.fee_rest hk a r
  exact ⟨by omega,.inr ⟨n,by omega,v.2.1⟩⟩

theorem minus_unique (hk : 3≤k) (a : Optimal D.A k) (b : (i,t) ∈ D.losses)
    (c : (j,u) ∈ D.losses) : i=j ∧ t=u := by
  obtain ⟨x,p,q⟩ := D.loss_arity hk a b
  obtain ⟨y,h,g⟩ := D.loss_arity hk a c
  obtain ⟨r,f,_⟩ := D.ternary_root hk a x
  have e := (D.loss_fee hk a f b).2
  have v := (D.loss_fee hk a f c).2
  have w : i=j := by
    by_contra n
    rcases e with ⟨rfl,z⟩|⟨n₁,z,m⟩
    · rcases v with ⟨t,_⟩|v
      · exact n t.symm
      omega
    rcases v with v|⟨n₂,_,d⟩
    · omega
    have := D.fee_pair hk a n₁ n₂ n
    omega
  subst j
  refine ⟨rfl,?_⟩
  by_cases n : i=r
  · subst i
    by_contra w
    have s : ({t,u} : Finset D.Gate) ⊆ D.joint r :=
      insert_subset q (singleton_subset_iff.mpr g)
    have l := D.debit_subset hk a s
    rw [sum_pair w,debit,debit,p,h] at l
    have := D.root_cost hk a f
    have := D.root_demand hk a f
    omega
  exact D.root_alone hk a f n y x (D.loss_iff.mp c).1 (D.loss_iff.mp b).1

theorem negative_once (hk : 3≤k) (a : Optimal D.A k) :
    D.losses.card ≤ 1 ∧ (D.losses.Nonempty → (k-3)%4=3) := by
  constructor
  · apply card_le_one.mpr
    rintro ⟨i,t⟩ b ⟨j,u⟩ c
    exact Prod.ext (D.minus_unique hk a b c).1 (D.minus_unique hk a b c).2
  rintro ⟨⟨i,t⟩,h⟩
  obtain ⟨_,p,_⟩ := D.ternary_root hk a (D.loss_arity hk a h).1
  exact (D.loss_fee hk a p h).1

end Hex.Honey.World
