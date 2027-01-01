import GaugePrice

/-! For three or more panels, every optimum puts the lower half in a single panel and the upper half in each other panel. -/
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
variable {f g : ℕ → ℕ}
def schedule (d i j : ℕ) := if j=i then d/2 else upperHalf d

theorem schedule_le (d i j : ℕ) : schedule d i j≤upperHalf d := by
  unfold schedule upperHalf
  split <;> omega

theorem schedule_works (J : Finset ℕ) (d i : ℕ) : Coverage J (schedule d i) d := by
  intro j _ k _ e
  unfold schedule upperHalf
  split_ifs <;> omega

theorem schedule_cost (b : 2≤J.card) (u : i ∈ J) (d : ℕ) :
    (∑ j ∈ J, schedule d i j)=price J.card d := by
  rw [← sum_erase_add _ _ u]
  have g : (∑ j ∈ J.erase i, schedule d i j)= (J.card-1)*upperHalf d := by
    calc
      _ = ∑ _j ∈ J.erase i, upperHalf d := by
        exact sum_congr rfl fun _ h => if_neg (mem_erase.mp h).1
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem u]
  rw [g,show J.card-1=(J.card-2)+1 by omega,add_mul,one_mul,price,
    show schedule d i i=d/2 from if_pos rfl]
  unfold upperHalf
  omega

theorem tight_sum (p : ∀ i ∈ J, f i≤g i) (q : (∑ i ∈ J, f i)=(∑ i ∈ J, g i)) :
    ∀ i ∈ J, f i=g i := by
  intro i u
  have l : (∑ j ∈ J.erase i, f j) ≤ ∑ j ∈ J.erase i, g j :=
    sum_le_sum fun j v => p j (mem_erase.mp v).2
  rw [← sum_erase_add _ f u,← sum_erase_add _ g u] at q
  have := p i u
  omega

theorem balanced (h : Coverage J f d) (b : 3≤J.card)
    (p : (∑ i ∈ J, f i)=price J.card d) :
    ∃ i ∈ J, ∀ j ∈ J, f j=schedule d i j := by
  obtain ⟨i,u,j,v,m,g,l,r,w⟩ := middle_cost h (by omega)
  have c : ((J.erase i).erase j).card=J.card-2 := by
    rw [card_erase_of_mem v,card_erase_of_mem u];omega
  have t : (∑ _ ∈ (J.erase i).erase j, upperHalf d)=∑ k ∈ (J.erase i).erase j, f k := by
    rw [sum_const,smul_eq_mul,c]
    unfold price at p
    omega
  obtain ⟨k,a⟩ := card_pos.mp (show 0<((J.erase i).erase j).card by omega)
  have z := tight_sum (fun x o => g x (mem_erase.mp o).2) t k a
  obtain ⟨e,b'⟩ := mem_erase.mp (mem_erase.mp a).2
  have y := h k b' i u e
  refine ⟨i,u,fun j w => (tight_sum ?_ ((schedule_cost (by omega) u d).trans p.symm) j w).symm⟩
  intro j o
  by_cases B : j=i
  · subst j
    rw [schedule,if_pos rfl]
    unfold upperHalf at z
    omega
  exact (schedule_le d i j).trans (g j (mem_erase.mpr ⟨B,o⟩))

end Forests
end Hex.Honey
