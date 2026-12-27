import Labels
import Pair17

/-! All positive orders, including the first failures of recovery
from one moment. Larger strips can retain every coefficient. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

def CompleteLaw := ∀ k, 7≤k → Family k ((k-3)/4) ((k-3)%4)

def fourWay (k : ℕ) := ∃ A, JointOptimal A k ∧ (slice k (costSum A id)).ncard=4

theorem fourWay_for (g : Family k n r) (p : 0<n) :
    fourWay k ↔ 5≤n ∧ r=3 := by
  rw [fourWay,g.fibre_values p]
  have v := g.small
  constructor
  · rintro ⟨d,h,t⟩
    have : d=3 := by
      rcases show d≤1 ∨ d=2 ∨ d=3 by omega with y|y|y
      · rw [show d-1=0 by omega] at t;contradiction
      · rw [y] at t;contradiction
      exact y
    omega
  intro h
  exact ⟨3,by omega,rfl⟩

theorem higher (a : JointOptimal A k) (h : 7≤k)
    (g : Family k ((k-3)/4) ((k-3)%4))
    (j : J k=2^((k-3)%4)*total ((k-3)/4)) (t : ℕ) :
    ∃ B : Finset Pt, B.card=H k+t ∧ Hexagonal B ∧ HasPerfect B ∧ forcing B=k ∧
      (maxima B).card=(maxima A).card ∧ frequency B=frequency A := by
  obtain ⟨W,u,e⟩ := g.member a
  obtain ⟨x,y⟩ := words_iff.mp u
  have z : k=3+4*((k-3)/4)+W.sum := by omega
  obtain ⟨B,b⟩ := word_output x (by omega) z t
  refine ⟨B,b.card,b.hex,b.pm,b.level,?_,(funext b.bins).trans e.symm⟩
  rw [b.size,a.2,j,y]

variable (g : CompleteLaw) (v : T 6=1)
include g v

theorem across_moments (h : 1≤k) (a : JointOptimal A k) (b : JointOptimal B k) :
    sameMoments A B ↔ frequency A=frequency B := by
  by_cases p : 7≤k
  · exact (g k p).moments a b
  exact ⟨fun e => injective_small v h (by omega) a b e.1,graph_moments a b⟩

theorem failures (h : 1≤k) : meanFails k ↔ 17≤k ∧ 2≤(k-3)%4 := by
  by_cases p : 7≤k
  · rw [(g k p).fails]
    omega
  exact iff_of_false (by
    rintro ⟨A,B,a,b,e,f⟩
    exact f (injective_small v h (by omega) a b e)) (by omega)

theorem quadruples (h : 1≤k) : fourWay k ↔ 26≤k ∧ (k-3)%4=3 := by
  by_cases p : 7≤k
  · rw [fourWay_for (g k p) (by omega)]
    omega
  have u : ¬meanFails k := fun e => by have := (failures g v h).mp e;omega
  exact iff_of_false (by
    rintro ⟨A,a,e⟩
    rw [(slice_bound_iff k).mp u A a] at e
    contradiction) (by omega)

end Hex.Honey.Radial