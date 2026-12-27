import FibreCounts

/-! A sharp maximum at every length, including the exact failure
threshold for recovering a joint spectrum from just the first moment. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

theorem build_asym (d : ℕ) (h : d+1≤r) (l : 2*(d+1)≤m) :
    ∃ W ∈ words m r, asym W=d+1 := by
  induction d generalizing m r with
  | zero =>
    let W := List.replicate (m-2) 0
    have a : W.length=m-2 := by simp [W]
    have b : W.sum=0 := by simp [W]
    have c : asym W=0 := by have := asym_sum W;omega
    refine ⟨box r 0 W,words_iff.mpr ?_,?_⟩
    · rw [box_length,box_sum];omega
    rw [box_asym,c,if_neg (by omega)]
  | succ d ih =>
    obtain ⟨W,u,e⟩ := ih (m:=m-2) (r:=r-1) (by omega) (by omega)
    obtain ⟨x,y⟩ := words_iff.mp u
    refine ⟨box 1 0 W,words_iff.mpr ?_,?_⟩
    · rw [box_length,box_sum];omega
    rw [box_asym,e,if_neg (by decide)]

def breadth (n r : ℕ) := 2^(min r ((n+1)/2)-1)

def meanFails (k : ℕ) := ∃ A B, JointOptimal A k ∧ JointOptimal B k ∧
    costSum A id=costSum B id ∧ frequency A≠frequency B

theorem slice_bound_iff (k : ℕ) :
    ¬meanFails k ↔ ∀ A, JointOptimal A k → (slice k (costSum A id)).ncard=1 := by
  constructor
  · intro p A a
    apply Set.ncard_eq_one.mpr
    refine ⟨frequency A,Set.ext fun f => ?_⟩
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨B,b,v,rfl⟩
      exact by_contra fun e => p ⟨B,A,b,a,v,e⟩
    rintro rfl
    exact ⟨A,a,rfl,rfl⟩
  rintro p ⟨A,B,a,b,g,h⟩
  obtain ⟨f,w⟩ := Set.ncard_eq_one.mp (p A a)
  have x : frequency A ∈ slice k (costSum A id) := ⟨A,a,rfl,rfl⟩
  have y : frequency B ∈ slice k (costSum A id) := ⟨B,b,g.symm,rfl⟩
  rw [w,Set.mem_singleton_iff] at x y
  exact h (x.trans y.symm)

namespace Family
variable (g : Family k n r)
include g

theorem fibre_bound (a : JointOptimal A k) :
    (slice k (costSum A id)).ncard≤breadth n r := by
  obtain ⟨W,u,e⟩ := g.member a
  obtain ⟨x,y⟩ := words_iff.mp u
  have := asym_sum W
  have := asym_le W
  rw [g.fibre a u e,breadth]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fibre_attained :
    ∃ A, JointOptimal A k ∧ (slice k (costSum A id)).ncard=breadth n r := by
  by_cases h : min r ((n+1)/2)=0
  · let W := r::List.replicate n 0
    have u : W ∈ words (n+1) r := words_iff.mpr (by simp [W])
    obtain ⟨A,a,e⟩ := g.realize W u
    have p := g.fibre_bound a
    rw [g.fibre a u e,breadth,h,Nat.zero_sub,pow_zero] at p
    refine ⟨A,a,?_⟩
    rw [g.fibre a u e,breadth,h,Nat.zero_sub,pow_zero]
    exact le_antisymm p (Nat.one_le_pow _ _ (by decide))
  let d := min r ((n+1)/2)-1
  obtain ⟨W,u,t⟩ := build_asym d (r:=r) (m:=n+1) (by unfold d;omega) (by unfold d;omega)
  obtain ⟨A,a,e⟩ := g.realize W u
  exact ⟨A,a,by rw [g.fibre a u e,breadth,t,Nat.add_sub_cancel]⟩

theorem fails : meanFails k ↔ 3≤n ∧ 2≤r := by
  constructor
  · intro p
    by_contra! z
    apply ((slice_bound_iff k).2 ?_) p
    intro A a
    have e := g.fibre_bound a
    have h : min r ((n+1)/2)-1=0 := by omega
    rw [breadth,h,pow_zero] at e
    have := g.possibilities a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at this
    omega
  intro p
  by_contra q
  obtain ⟨A,a,t⟩ := g.fibre_attained
  have u := g.small
  rw [(slice_bound_iff k).mp q A a,breadth] at t
  rcases show min r ((n+1)/2)-1=1 ∨ min r ((n+1)/2)-1=2 by omega with h|h <;>
    rw [h] at t <;> contradiction

end Family
end Hex.Honey.Radial