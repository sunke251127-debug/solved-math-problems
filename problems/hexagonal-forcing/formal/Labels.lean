import SharpMean
import TinyMean

/-! An intrinsic label for every joint optimizer, and the full
range of multiplicities of the first moment. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

namespace Family
variable (g : Family k n r)
include g

theorem read_iff (D : World) (a : JointOptimal D.A k) :
    D.Reading n W ↔ W ∈ words (n+1) r ∧ frequency D.A=readout k W := by
  refine ⟨g.decode D a W,?_⟩
  rintro ⟨u,e⟩
  obtain ⟨L,p⟩ := g.charts D a
  obtain ⟨v,f⟩ := g.decode D a L p
  obtain ⟨x,y⟩ := words_iff.mp u
  obtain ⟨l,t⟩ := words_iff.mp v
  rcases (spectrum_iff k x l (y.le.trans g.small) (y.trans t.symm)).mp
      (e.symm.trans f) with h|h
  · rw [h]
    exact p
  rw [h]
  exact p.backwards

theorem all_readings (a : JointOptimal A k) :
    ∃ W ∈ words (n+1) r, ∀ D : World, D.A=A → ∀ L, D.Reading n L ↔ L=W ∨ L=W.reverse := by
  obtain ⟨W,w,e⟩ := g.member a
  obtain ⟨x,y⟩ := words_iff.mp w
  refine ⟨W,w,?_⟩
  intro D d L
  subst A
  rw [g.read_iff D a,e]
  constructor
  · rintro ⟨t,f⟩
    obtain ⟨l,s⟩ := words_iff.mp t
    exact (spectrum_iff k l x (s.le.trans g.small) (s.trans y.symm)).mp f.symm
  rintro (rfl|rfl)
  · exact ⟨w,rfl⟩
  exact ⟨reverse_words w,((readout_iff _ _ _).mpr (reverse_output k (y.le.trans g.small))).symm⟩

theorem all_words (u : W ∈ words (n+1) r) :
    ∃ A, JointOptimal A k ∧ ∀ D : World, D.A=A → D.Reading n W := by
  obtain ⟨A,a,e⟩ := g.realize W u
  refine ⟨A,a,fun D h => ?_⟩
  subst A
  exact (g.read_iff D a).mpr ⟨u,e⟩

theorem class_invariant (D E : World) (a : JointOptimal D.A k) (b : JointOptimal E.A k) :
    frequency D.A=frequency E.A ↔ ∀ W, D.Reading n W ↔ E.Reading n W := by
  constructor
  · intro h W
    rw [g.read_iff D a,g.read_iff E b,h]
  intro h
  obtain ⟨W,w⟩ := g.charts D a
  exact (g.decode D a W w).2.trans (g.decode E b W ((h W).mp w)).2.symm

theorem fibre_values (hn : 1≤n) (s : ℕ) :
    (∃ A, JointOptimal A k ∧ (slice k (costSum A id)).ncard=s) ↔
      ∃ d, d≤min r ((n+1)/2) ∧ s=2^(d-1) := by
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨W,u,e⟩ := g.member a
    obtain ⟨x,y⟩ := words_iff.mp u
    have := asym_le W
    have := asym_sum W
    exact ⟨asym W,by omega,g.fibre a u e⟩
  rintro ⟨d,h,rfl⟩
  by_cases w : r=0
  · obtain ⟨A,a,p⟩ := g.fibre_attained
    exact ⟨A,a,by rw [p,breadth,show min r ((n+1)/2)=d by omega]⟩
  obtain ⟨W,u,x⟩ := build_asym (d-1) (r:=r) (m:=n+1) (by omega) (by omega)
  obtain ⟨A,a,p⟩ := g.realize W u
  exact ⟨A,a,by rw [g.fibre a u p,x,Nat.add_sub_cancel]⟩

end Family
end Hex.Honey.Radial