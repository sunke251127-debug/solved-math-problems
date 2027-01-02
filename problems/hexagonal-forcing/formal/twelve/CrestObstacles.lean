import CrestTest
import CutTests

/-! Nine pairs of asymmetric witnesses are enough for the optimality of the four fixed tests. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

namespace Query
open Books.Sections
variable {s : Finset ℕ} {l : List ℕ}

def Separates (s : Finset ℕ) : Prop :=
  ∀ ⦃A B : Finset Pt⦄, Optimal A 10 → Optimal B 10 →
    Asymmetric A → Asymmetric B →
    (∀ m ∈ s, (read A m).card=(read B m).card) →
    (Combined fullRows A ↔ Combined fullRows B)

def answer (l : List ℕ) := Test (l.count 37) (l.count 51) (l.count 24) (l.count 29)

theorem sample (h : l ∈ samples) :
    ∃ A : Finset Pt, Optimal A 10 ∧ Asymmetric A ∧ (Combined fullRows A ↔ answer l) ∧
      ∀ m, (read A m).card=l.count m := by
  obtain ⟨D,o,a,y,p,f,rfl⟩ := sample_exists h
  have t (m) := (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally p f m)
  refine ⟨D.A,o,a,?_,t⟩
  rw [four_values (m:=24) (n:=29) o (.inl rfl) (.inl rfl),t,t,t,t,answer]

def opposite (t : Trial) :=
  Sound [] t ∧ answer t.1 ∧ ¬answer t.2.1

def pairs : List Trial := [
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37,68,20],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,37,24,64,29,59],[20,29,59,68]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,37,24,64,29,59],[2,29,59]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,37,24,64,33,55],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,81,51,42,24,64,33,55],[37,42,81]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,37,24,64,51,37,24,64],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,51,72,24,64,24,64],[2,37,72]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,37,24,64,33,55],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37,64,24],[24,33,55,64]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,64,24,64,24],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,51,51,72,24,64,24,64],[2,51,72]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37,64,24],[2,24,64]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,46,42,24,64,24,64],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,24,64,51,37,64,24],[37,42,46,51]),
  ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,42,46,33,55,24,64],
   [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,81,51,42,24,64,33,55],[46,51,81])]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 18000000 in
theorem genuine : ∀ t ∈ pairs, opposite t := by
  simp only [opposite,answer,Test]
  decide +kernel

theorem hit (r : Separates s) : Books.Sections.Meets s (demands pairs) := by
  intro t i
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp i
  obtain ⟨⟨v,w,_,h⟩,yes,no⟩ := genuine x e
  obtain ⟨A,o,a,p,f⟩ := sample v
  obtain ⟨B,u,b,q,g⟩ := sample w
  by_contra! z
  apply no
  apply q.mp
  refine (r o u a b ?_).mp (p.mpr yes)
  intro m d
  rw [f,g]
  by_cases i : m ∈ x.1++x.2.1
  · exact ((h m i).resolve_left (by simp)).resolve_left (fun k => z m k d)
  simp only [List.mem_append,not_or] at i
  rw [List.count_eq_zero_of_not_mem i.1,List.count_eq_zero_of_not_mem i.2]

def best (s : Finset ℕ) : Prop :=
  s={24,29,37,51} ∨ s={29,37,51,64} ∨ s={24,37,51,59} ∨ s={37,51,59,64}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem finite : ∀ u ∈ Books.Sections.search 4 (demands pairs), best u.toFinset := by
  unfold best
  decide +kernel

theorem best_size (v : best s) : s.card=4 := by
  rcases v with rfl|rfl|rfl|rfl <;> decide

theorem fixed_lower (r : Separates s) (b : s.card≤4) : best s := by
  obtain ⟨v,h,i⟩ := search_complete (hit r) b
  have e := finite v h
  exact (eq_of_subset_of_card_le i (b.trans (best_size e).ge)) ▸ e

theorem bound (r : Separates s) : 4≤s.card := by
  by_cases h : s.card≤4
  · exact (best_size (fixed_lower r h)).ge
  omega

end Query

end Completion

end Hex.Honey.Grow.Saddle.Gauge
