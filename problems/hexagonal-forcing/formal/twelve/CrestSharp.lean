import CrestDecision

/-! Depth two is impossible even under the extra promise of asymmetry. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 16384

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

namespace Query
open Books.Sections

def small : List ℕ := [2,7,16,20,24,29,33,37,42,46,51,55,59,64,68,72,81]

theorem obstruction (m : ℕ) : block m := by
  have h : ∀ n ∈ 0::small, block n := by
    simp only [block,flat]
    decide +kernel
  by_cases p : m ∈ small
  · exact h _ (List.mem_cons_of_mem _ p)
  have t : ∀ a ∈ pairs, ∀ z ∈ a.1++a.2.1, z ∈ small := by decide +kernel
  obtain ⟨x,i,y,j,_,_,_,q⟩ := h 0 (by simp)
  have misses (a) (v : a ∈ pairs) : a.1.count m=0 ∧ a.2.1.count m=0 := by
    have n : m ∉ a.1++a.2.1 := fun w => p (t _ v _ w)
    simp only [List.mem_append,not_or] at n
    exact ⟨List.count_eq_zero_of_not_mem n.1,List.count_eq_zero_of_not_mem n.2⟩
  obtain ⟨w,v⟩ := misses x i
  obtain ⟨r,s⟩ := misses y j
  exact ⟨x,i,y,j,w.trans v.symm,w.trans r.symm,r.trans s.symm,q⟩

theorem no_two (m : ℕ) (r : ℕ → ℕ) : ¬ Twice m r := by
  intro h
  obtain ⟨x,i,y,j,a,b,c,f⟩ := obstruction m
  exact f _ (cannot r h x i a) (by rw [b];exact cannot r h y j c)

end Query

end Completion

end Hex.Honey.Grow.Saddle.Gauge
