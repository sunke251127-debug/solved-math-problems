import GaugeScore
import GaugeRound
import GaugeCost

/-! Adaptive optimum for unrestricted repetition, including erasures and arbitrary wrong replies. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {A : Finset (Multiset ℕ)} {F' : Multiset ℕ → ℕ} {H : ℕ → Multiset ℕ}

theorem swaps_single (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Singles (indices x z) (caseTable n x y z) := by
  intro m
  let y₀ := query m (sheet (cells n) x y z (reserve x y z)) -
    query m (Multiset.replicate 6 0)
  have reply (j : ℕ) (t : j ∈ indices x z) (g : m ∉ panel n j) :
      query m (caseTable n x y z j)=y₀ := by
    have h := omitted_value p s t m
    rw [if_neg g] at h
    unfold y₀
    omega
  by_cases b : ∃ i ∈ indices x z, m ∈ panel n i
  · obtain ⟨i,u,h⟩ := b
    refine ⟨i,u,y₀,fun j t => reply j (mem_erase.mp t).2 ?_⟩
    exact fun f => disjoint_left.mp
      (panel_split p s (mem_erase.mp t).2 u (mem_erase.mp t).1) f h
  have A₀ := enough p
  obtain ⟨i,u⟩ := card_pos.mp (show 0<(indices x z).card by omega)
  exact ⟨i,u,y₀,fun j t => reply j (mem_erase.mp t).2
    (fun f => b ⟨j,(mem_erase.mp t).2,f⟩)⟩

theorem adaptive (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Search (packets n x y z) b (fun _ => e+1) r ↔ (x+z-1)*(e+1)+r≤b+1 := by
  constructor
  · intro w
    have a := single_depth (swaps_single p s)
      (fun _ u => omitted p s (mem_Ico.mp u).1 (mem_Ico.mp u).2)
      (omitted_inj p s) (enough p) (fun _ _ => Nat.succ_pos e) w
    rwa [sum_const,smul_eq_mul,indices_card] at a
  intro w
  have d := enough p
  rw [indices_card] at d
  have g := odd_price d e
  obtain ⟨P,q,c,a⟩ := (with_repeats (r:=0) (e:=e) (b:=price (x+z-1) (2*e+1))
    p s).mpr (by rw [zero_add])
  exact c.margin.win (by omega)

theorem adaptive_plain (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Search (packets n x y z) b (fun _ => 1) 0 ↔ x+z-2≤b := by
  rw [adaptive (e:=0) p s]
  omega

end Forests
end Hex.Honey
