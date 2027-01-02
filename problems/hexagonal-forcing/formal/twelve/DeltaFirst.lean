import DeltaDuo

/-! At order fourteen both triples are forced. This is a universal restriction over all optimal systems. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {s : D.Gate} {q : ℕ} {X Y : Multiset ℕ}

theorem Duo.small (v : Duo 119 q X Y) :
    q=2 ∧ X={57,97,84} ∧ Y={57,97,84} := by
  obtain ⟨x,y,h⟩ := v
  rcases h with ⟨z,e,f,g⟩|⟨_,e,f,g⟩
  · have := f.min_two
    have := g.min_two
    rw [show x=57 by omega] at f
    rw [show y=57 by omega] at g
    exact ⟨z,f.first_two,g.first_two⟩
  have := f.min_four
  have := g.min_four
  omega

theorem first_duo (a : Optimal D.A 14) (f : t ∈ D.forks 3)
    (g : s ∈ D.forks 3) (n : t≠s) :
    D.widths t={57,97,84} ∧ D.widths s={57,97,84} ∧ Shores.Delta.variation D.A=6 := by
  obtain ⟨r,p,_⟩ := D.ternary_root (by decide) a f
  have v := (D.duo_rule (by decide) a p f g n).2
  have m : D.A.card=119 := a.2.2.2.trans (formula _)
  rw [m] at v
  obtain ⟨_,c,d⟩ := v.small
  refine ⟨c,d,seen_six (by decide) a f g n ?_⟩
  rw [m,c,d]
  intro x i y j
  simp at i j
  omega

theorem four_threshold (hk : 3≤k) (a : Optimal D.A k)
    (w : Shores.Delta.variation D.A=4) :
    18≤k ∧ k%4=2 := by
  have e : (D.forks 3).card=2 := by rw [D.forks_value hk a,w]
  obtain ⟨t,s,n,c⟩ := card_eq_two.mp e
  by_cases b : k=14
  · subst k
    have h := (D.first_duo (t:=t) (s:=s) a (by rw [c];simp) (by rw [c];simp) n).2.2
    omega
  have l := (maximum_triples (by omega : 1≤k)).1 D a
  unfold trineCapacity at l
  split_ifs at l <;> omega

end World
end Hex.Honey
