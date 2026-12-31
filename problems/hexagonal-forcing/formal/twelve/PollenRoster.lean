import PollenGoal
import PollenCodes
import TrellisReal

/-! Regroup the total time on ANY complete set of orbit representatives, without choosing a privileged embedding for each tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge

variable {A : Finset Pt} {r : Fin n → Finset Pt} {L : List ℕ}

theorem same_number (g : i ∈ cases32) (v : j ∈ cases32)
    (x : OfTree (i+1) A) (y : OfTree (j+1) A) : i=j := by
  have a : i<shelf.length := by rw [length_shelf];exact mem_range.mp g
  have b : j<shelf.length := by rw [length_shelf];exact mem_range.mp v
  have c := unique_frame x y (Congruent.refl _)
  simp only [sheet,Nat.add_sub_cancel,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    Option.getD_some] at c
  have e : shelf.get ⟨i,a⟩=shelf.get ⟨j,b⟩ := c
  exact congrArg Fin.val (distinct_frames.get_inj_iff.mp e)

noncomputable def bucket (r : Fin n → Finset Pt) (j : ℕ) : Finset (Fin n) :=
  univ.filter (fun k => OfTree (j+1) (r k))

theorem inside {l : Fin n} : l ∈ bucket r j ↔ OfTree (j+1) (r l) := by simp [bucket]

theorem bucket_count (h : Grow.Represents (fun A => Optimal A 10) r) (j : ℕ) :
    CountsClasses (OfTree (j+1)) (bucket r j).card := by
  let e := Fintype.equivFin ↥(bucket r j)
  rw [← Fintype.card_coe]
  refine ⟨fun i => r (e.symm i).val,?_⟩
  apply separated_complete stable_tree (fun i => inside.mp (e.symm i).property)
  · intro i l g
    apply e.symm.injective
    apply Subtype.ext
    exact ((h.2 _).mp (h.1 (e.symm l).val)).unique g (Congruent.refl _)
  intro A a
  obtain ⟨i,b⟩ := ((h.2 A).mp a.1).exists
  refine ⟨e ⟨i,inside.mpr (stable_tree b.symm a)⟩,?_⟩
  rw [Equiv.symm_apply_apply]
  exact b

def Tallies := ∀ i ∈ cases32, CountsClasses (OfTree (i+1)) (shapes i)

theorem weighted {p : Scale} (b : Tallies) (w : p.weight=shapes)
    (z : Grow.Represents (fun A => Optimal A 10) r) (t : Plan) (L : List ℕ) :
    bill p L t=∑ l : Fin n, (t.run (readout L (r l))).2 := by
  let F (l : Fin n) := (t.run (readout L (r l))).2
  have h (i : ℕ) (g : i ∈ cases32) :
      p.weight i*(t.run (series L i)).2=∑ l ∈ bucket r i, F l := by
    rw [w,← (bucket_count z i).unique (b i g)]
    have y (l : Fin n) (e : l ∈ bucket r i) : F l=(t.run (series L i)).2 := by
      unfold F
      rw [on_shape (inside.mp e) g]
    rw [sum_congr rfl y,sum_const,smul_eq_mul]
  unfold bill paid
  rw [sum_congr rfl h]
  simp only [bucket,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro l _
  obtain ⟨i,g,e⟩ := labels_exist (z.1 l)
  rw [sum_eq_single_of_mem i g]
  · exact if_pos e
  intro j v f
  exact if_neg (fun a => f (same_number v g a e))

end Books.Sections.Policy.Pollen
end Hex.Honey
