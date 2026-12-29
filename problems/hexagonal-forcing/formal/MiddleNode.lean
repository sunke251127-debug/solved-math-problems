import AreaLeaves
import PathLeg

/-! All area minimizers at eleven have a central six-end region,
two four-end hubs and two six-end leaves. The two central interfaces
can have the same hue. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate}
set_option maxHeartbeats 900000

def MiddleNode (j : D.Area) : Prop := j ∉ D.hubs ∧ (D.joint j).card=2 ∧
    ∀ i, i ∉ D.hubs → i≠j → (D.joint i).card=1

theorem eleven_center (a : Optimal D.A 11) :
    D.Alternates ∧ ∃ j, D.MiddleNode j := by
  obtain ⟨q,b,w⟩ := D.regular_optimum (n:=2) a
  refine ⟨q,?_⟩
  let X := univ \ D.hubs
  have cx : X.card=3 := by
    rw [show X=univ \ D.hubs from rfl,card_sdiff_of_subset (subset_univ _),card_univ,w,b]
  let f (i) := (D.joint i).card
  have pos (i) : 1≤f i := card_pos.mpr (D.joint_exists (by omega) i)
  have tot : ∑ i ∈ X, f i=4 := by
    have z := q.six_degree (D.start_tree (by omega))
    simp only [D.ties_all,univ_inter,b] at z
    exact z
  have large : ∃ j ∈ X, 2≤f j := by
    by_contra! r
    have v : ∑ i ∈ X, f i ≤ ∑ _i ∈ X, (1:ℕ) :=
      sum_le_sum (fun i t => by have := r _ t;omega)
    simp [cx,tot] at v
  obtain ⟨j,m,d⟩ := large
  have ca : (X.erase j).card=2 := by rw [card_erase_of_mem m,cx]
  have q1 : ∑ i ∈ X.erase j, f i+f j=4 := (sum_erase_add _ f m).trans tot
  have q2 : ∑ _i ∈ X.erase j, (1:ℕ) ≤ ∑ i ∈ X.erase j, f i := sum_le_sum (fun i _ => pos i)
  simp only [sum_const,smul_eq_mul,mul_one,ca] at q2
  refine ⟨j,(mem_sdiff.mp m).2,show f j=2 by omega,?_⟩
  intro i n g
  have p : i ∈ X.erase j := mem_erase.mpr ⟨g,mem_sdiff.mpr ⟨mem_univ _,n⟩⟩
  have cb : ((X.erase j).erase i).card=1 := by rw [card_erase_of_mem p,ca]
  have q3 := sum_erase_add _ f p
  have q4 : ∑ _i ∈ (X.erase j).erase i, (1:ℕ) ≤ ∑ i ∈ (X.erase j).erase i, f i :=
    sum_le_sum (fun i _ => pos i)
  simp only [sum_const,smul_eq_mul,mul_one,cb] at q4
  have := pos i
  change f i=1
  omega

end Hex.Honey.World
