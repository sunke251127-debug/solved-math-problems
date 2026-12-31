import CrestObstacles

/-! Four predetermined readings are necessary and sufficient. Three adaptive queries suffice, and all possible first questions for a depth-two rule are excluded. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

namespace Query
open Books.Sections

def Calculates (s : Finset ℕ) : Prop :=
  ∀ ⦃A B : Finset Pt⦄, Optimal A 10 → Optimal B 10 →
    (∀ m ∈ s, (read A m).card=(read B m).card) →
    (Combined fullRows A ↔ Combined fullRows B)

theorem choose_four {s : Finset ℕ} (u : m=24 ∨ m=64) (v : n=29 ∨ n=59)
    (i : m ∈ s) (j : n ∈ s) (x : 37 ∈ s) (y : 51 ∈ s) : Calculates s := by
  intro A B a b e
  rw [four_values a u v,four_values b u v,e _ i,e _ j,e _ x,e _ y]

theorem all_four {s : Finset ℕ} (h : best s) : Calculates s := by
  rcases h with rfl|rfl|rfl|rfl
  · exact choose_four (.inl rfl) (.inl rfl) (by decide) (by decide) (by decide) (by decide)
  · exact choose_four (.inr rfl) (.inl rfl) (by decide) (by decide) (by decide) (by decide)
  · exact choose_four (.inl rfl) (.inr rfl) (by decide) (by decide) (by decide) (by decide)
  exact choose_four (.inr rfl) (.inr rfl) (by decide) (by decide) (by decide) (by decide)

theorem least_fixed {s : Finset ℕ} (k : s.card≤4) :
    (Calculates s ↔ best s) ∧ (Separates s ↔ best s) := by
  have r : Calculates s → Separates s := fun v _ _ a b _ _ => v a b
  exact ⟨⟨fun e => fixed_lower (r e) k,all_four⟩,⟨fun e => fixed_lower e k,r ∘ all_four⟩⟩

def adaptive (f : ℕ → ℕ) : Prop :=
  if f 37=0 then f 51=0 else if f 37=1 then f 24+f 29=1 else True

theorem three (o : Optimal A 10) :
    Combined fullRows A ↔ adaptive (fun i => (read A i).card) := by
  rw [four_values (m:=24) (n:=29) o (.inl rfl) (.inl rfl)]
  have t : ∀ u ∈ album,
      Test (u.2.2.count 37) (u.2.2.count 51) (u.2.2.count 24) (u.2.2.count 29) ↔
        adaptive (fun i => u.2.2.count i) := by
    simp only [Test,adaptive]
    decide +kernel
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨u,h,g⟩ := exhibit_entry (D:=D) o
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  simp only [f]
  exact t _ h

def Twice (m : ℕ) (second : ℕ → ℕ) : Prop :=
  ∀ ⦃A B : Finset Pt⦄, Optimal A 10 → Optimal B 10 → Asymmetric A → Asymmetric B →
    (read A m).card=(read B m).card →
    (read A (second (read A m).card)).card=(read B (second (read A m).card)).card →
    (Combined fullRows A ↔ Combined fullRows B)

def flat (m : ℕ) (x y : Trial) : Prop :=
  x.1.count m=x.2.1.count m ∧ x.1.count m=y.1.count m ∧ y.1.count m=y.2.1.count m ∧
    ∀ k ∈ x.2.2, k ∉ y.2.2

def block (m : ℕ) : Prop := ∃ x ∈ pairs, ∃ y ∈ pairs, flat m x y

theorem cannot (r : ℕ → ℕ) (tw : Twice m r) (x : Trial) (a : x ∈ pairs)
    (e : x.1.count m=x.2.1.count m) : r (x.1.count m) ∈ x.2.2 := by
  obtain ⟨⟨v,w,_,h⟩,yes,no⟩ := genuine x a
  obtain ⟨A,o,k,p,f⟩ := sample v
  obtain ⟨B,u,b,q,g⟩ := sample w
  by_contra z
  apply no
  apply q.mp
  refine (tw o u k b (by rw [f,g,e]) ?_).mp (p.mpr yes)
  rw [f m,f,g]
  by_cases i : r (x.1.count m) ∈ x.1++x.2.1
  · exact ((h _ i).resolve_left (by simp)).resolve_left z
  simp only [List.mem_append,not_or] at i
  rw [List.count_eq_zero_of_not_mem i.1,List.count_eq_zero_of_not_mem i.2]

end Query

end Completion

end Hex.Honey.Grow.Saddle.Gauge
