import TreeDecide

namespace Screening.TreeTests
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def update (x : ι → Bool) (i : ι) (a : Bool) := fun j => if j=i then a else x j

def readTree : List ι → (ι → Bool) → Strategy ι
  | [], x => .ask (gate ∅ x) .done .done
  | i::l, x => .ask (probe i) (readTree l (update x i true)) (readTree l (update x i false))

theorem read_depth (l : List ι) (x : ι → Bool) :
    height (readTree l x)=l.length+1 := by
  induction l generalizing x <;> simp_all [height,readTree]

theorem read_limit (l : List ι) (x : ι → Bool) {b : ℕ} (h : 2*Fintype.card ι+2 ≤ b) :
    bounded b (readTree l x) := by
  induction l generalizing x with
  | nil => exact ⟨(gate_cap ∅ x).trans (by simpa using h),trivial,trivial⟩
  | cons i l ih => exact ⟨(probe_cap i).trans h,ih _,ih _⟩

omit [Fintype ι] in
theorem update_ok {l : List ι} {i : ι} {x y : ι → Bool} {a : Bool}
    (h : ∀ j ∉ i::l, y j=x j) (e : y i=a) :
    ∀ j ∉ l, y j=update x i a j := by
  intro j hj
  by_cases k : j=i
  · subst j
    simpa [update] using e
  simp only [update,if_neg k]
  exact h j (by simp [k,hj])

theorem read_exact (l : List ι) (x : ι → Bool) (z t : State ι)
    (p : ∀ j ∉ l, z.1 j=x j) (q : ∀ j ∉ l, t.1 j=x j)
    (a : together (readTree l x) z t) : z=t := by
  induction l generalizing x with
  | nil =>
    have u : z.1=x := funext fun j => p j (by simp)
    have v : t.1=x := funext fun j => q j (by simp)
    have d : hit (gate ∅ x) z ↔ hit (gate ∅ x) t := by
      rcases a with ⟨g,h,_⟩|⟨g,h,_⟩
      · exact iff_of_true g h
      exact iff_of_false g h
    rw [gate_answer,gate_answer,u,v] at d
    exact Prod.ext (u.trans v.symm) (Bool.eq_iff_iff.mpr (by simpa using d))
  | cons i l ih =>
    rw [readTree,together,probe_answer,probe_answer] at a
    rcases a with ⟨g,h,d⟩|⟨g,h,d⟩
    · exact ih _ (update_ok p g) (update_ok q h) d
    exact ih (update x i false) (update_ok p (by simpa using g))
      (update_ok q (by simpa using h)) d

theorem adaptive_exact {b : ℕ} (h : 2*Fintype.card ι+2 ≤ b) :
    ∃ p : Strategy ι, solves p univ ∧ bounded b p ∧ height p = Fintype.card ι+1 ∧
      ∀ t : Strategy ι, solves t univ → height p ≤ height t := by
  let p := readTree (univ : Finset ι).toList (fun _ => false)
  have d : height p = Fintype.card ι+1 := by
    unfold p
    rw [read_depth,length_toList,card_univ]
  refine ⟨p,?_,read_limit _ _ h,d,fun t u => d.le.trans (strategy_lower t u)⟩
  intro z _ t _ a
  exact read_exact (univ : Finset ι).toList (fun _ => false) z t (by simp) (by simp) a

end Screening.TreeTests
