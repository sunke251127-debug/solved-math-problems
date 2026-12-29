import MeanPartition

/-! How many of the first moments have each possible multiplicity? -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

def firstWith (k s : ℕ) : Set ℤ := {m | ∃ A, JointOptimal A k ∧
  (costSum A id:ℤ)=m ∧ (slice k (costSum A id)).ncard=s}

noncomputable def bySize (m r s : ℕ) :=
  (packs (·≤·) m r).filter fun W => 2^(asym W-1)=s

def fourCount (n r : ℕ) := if r=3 then ((n+1)/2).choose 3 else 0

theorem mass_parts (n : ℕ) (h : r≤3) :
    spectraCount n r=meanCount (n+1) r+(bySize (n+1) r 2).card+3*(bySize (n+1) r 4).card ∧
    meanCount (n+1) r=(bySize (n+1) r 1).card+(bySize (n+1) r 2).card+
      (bySize (n+1) r 4).card := by
  let S := packs (·≤·) (n+1) r
  let f (s : ℕ) (W : List ℕ) := if 2^(asym W-1)=s then 1 else (0:ℕ)
  have v (s) : (bySize (n+1) r s).card=∑ W ∈ S, f s W := by rw [bySize,card_filter]
  have c : meanCount (n+1) r=∑ _W ∈ S, 1 := by simp [S,mean_count _ h]
  have e (W : List ℕ) (u : W ∈ S) :
      2^(asym W-1)=1+f 2 W+3*f 4 W ∧ 1=f 1 W+f 2 W+f 4 W := by
    have z := (asym_sum W).trans ((mem_packs.mp u).2.1.le.trans h)
    unfold f
    rcases show asym W=0 ∨ asym W=1 ∨ asym W=2 ∨ asym W=3 by omega with y|y|y|y <;>
      rw [y] <;> decide
  rw [total_packets n h,c,v 2,v 4,v 1,mul_sum,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib]
  exact ⟨sum_congr rfl fun W u => (e W u).1,sum_congr rfl fun W u => (e W u).2⟩

theorem four_size (n : ℕ) (h : r≤3) : (bySize (n+1) r 4).card=fourCount n r := by
  have g (W : List ℕ) (e : W ∈ packs (·≤·) (n+1) r) :
      2^(asym W-1)=4 ↔ asym W=3 := by
    have z := (asym_sum W).trans ((mem_packs.mp e).2.1.le.trans h)
    rcases show asym W=0 ∨ asym W=1 ∨ asym W=2 ∨ asym W=3 by omega with y|y|y|y <;>
      rw [y] <;> decide
  rw [fourCount,bySize]
  by_cases q : r=3
  · rw [if_pos q,← tight_count,← q,tight]
    congr 1
    exact filter_congr fun W e => (g W e).trans (by rw [q])
  rw [if_neg q,card_eq_zero,eq_empty_iff_forall_notMem]
  intro W w
  obtain ⟨u,v⟩ := mem_filter.mp w
  have := (g W u).mp v
  have := (asym_sum W).trans (mem_packs.mp u).2.1.le
  omega

namespace Family
variable (g : Family k n r)
include g

theorem with_range (s : ℕ) :
    firstWith k s=↑((bySize (n+1) r s).image (value k)) := by
  ext t
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨A,a,rfl,h⟩
    have p : (costSum A id:ℤ) ∈ firstSet k := ⟨A,a,rfl⟩
    rw [g.first_range,mean_reps n r k g.small,Finset.mem_coe,mem_image] at p
    obtain ⟨W,u,w⟩ := p
    have v := (mem_filter.mp u).1
    obtain ⟨B,b,e⟩ := g.realize W v
    have z : costSum B id=costSum A id := Int.natCast_inj.mp ((moment_of_reading b e).trans w)
    refine ⟨W,mem_filter.mpr ⟨u,?_⟩,w⟩
    rw [← g.fibre b v e,z,h]
  rintro ⟨W,u,rfl⟩
  obtain ⟨p,q⟩ := mem_filter.mp u
  have v := (mem_filter.mp p).1
  obtain ⟨A,a,e⟩ := g.realize W v
  exact ⟨A,a,moment_of_reading a e,(g.fibre a v e).trans q⟩

theorem with_size (s : ℕ) : (firstWith k s).ncard=(bySize (n+1) r s).card := by
  rw [g.with_range,Set.ncard_coe_finset,card_image_of_injOn]
  exact (mean_inj k n g.small).mono (fun _ h => (mem_filter.mp h).1)

theorem histogram :
    (firstWith k 4).ncard=fourCount n r ∧
    T k=(firstSet k).ncard+(firstWith k 2).ncard+3*(firstWith k 4).ncard ∧
    (firstSet k).ncard=(firstWith k 1).ncard+(firstWith k 2).ncard+(firstWith k 4).ncard := by
  rw [g.with_size,g.with_size,g.with_size,g.number,g.first_number]
  exact ⟨four_size n g.small,mass_parts n g.small⟩

end Family
end Hex.Honey.Radial