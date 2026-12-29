import WordFamily

/-! Exact sizes of the first-moment fibres on the set of spectra. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

def firstSet (k : ℕ) : Set ℤ :=
  {m | ∃ A, JointOptimal A k ∧ (costSum A id:ℤ)=m}

def slice (k : ℕ) (m : ℕ) : Set (ℕ → ℕ) :=
  {f | ∃ A, JointOptimal A k ∧ costSum A id=m ∧ frequency A=f}

theorem moment_of_reading (a : JointOptimal A k) (e : frequency A=readout k W) :
    (costSum A id:ℤ)=value k W := by
  obtain ⟨M,p⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  exact (slope_graph D.A).symm.trans (congrArg slope (output_of_graph D e))

namespace Family
variable (g : Family k n r)
include g

theorem first_range : firstSet k=↑((words (n+1) r).image (value k)) := by
  ext m
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨W,u,e⟩ := g.member a
    exact ⟨W,u,(moment_of_reading a e).symm⟩
  rintro ⟨W,u,rfl⟩
  obtain ⟨A,a,e⟩ := g.realize W u
  exact ⟨A,a,moment_of_reading a e⟩

theorem first_number : (firstSet k).ncard=meanCount (n+1) r := by
  rw [g.first_range,Set.ncard_coe_finset,mean_size n k g.small]

theorem fibre_set (a : JointOptimal A k) (u : W ∈ words (n+1) r) (e : frequency A=readout k W) :
    slice k (costSum A id)=↑((cousins W).image (readout k)) := by
  obtain ⟨x,y⟩ := words_iff.mp u
  have w := moment_of_reading a e
  ext f
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨B,b,p,rfl⟩
    obtain ⟨L,z,h⟩ := g.member b
    obtain ⟨l,t⟩ := words_iff.mp z
    refine ⟨L,mem_cousins.mpr ⟨l.trans x.symm,t.trans y.symm,?_⟩,h.symm⟩
    rw [← mean_iff k x l (y.le.trans g.small) (y.trans t.symm),← w,← moment_of_reading b h,p]
  rintro ⟨L,z,rfl⟩
  obtain ⟨l,t,h⟩ := mem_cousins.mp z
  obtain ⟨B,b,q⟩ := g.realize L (words_iff.mpr ⟨l.trans x,t.trans y⟩)
  refine ⟨B,b,?_,q⟩
  apply Int.natCast_inj.mp
  rw [moment_of_reading b q,w]
  exact ((mean_iff k x (l.trans x) (y.le.trans g.small) t.symm).mpr h).symm

theorem fibre (a : JointOptimal A k) (u : W ∈ words (n+1) r) (e : frequency A=readout k W) :
    (slice k (costSum A id)).ncard=2^(asym W-1) := by
  obtain ⟨x,y⟩ := words_iff.mp u
  rw [g.fibre_set a u e,Set.ncard_coe_finset,count_cousins _ x (y.le.trans g.small)]

theorem possibilities (a : JointOptimal A k) :
    (slice k (costSum A id)).ncard ∈ ({1,2,4} : Set ℕ) := by
  obtain ⟨W,u,e⟩ := g.member a
  have h := (asym_sum W).trans ((words_iff.mp u).2.le.trans g.small)
  rw [g.fibre a u e]
  rcases show asym W=0 ∨ asym W=1 ∨ asym W=2 ∨ asym W=3 by omega with t|t|t|t <;>
    rw [t] <;> simp

end Family
end Hex.Honey.Radial