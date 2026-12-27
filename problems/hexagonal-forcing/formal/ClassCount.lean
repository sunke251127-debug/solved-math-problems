import RootNumber
import HalfOrbit

/-! The number of minimum-area congruence classes. Its definition
uses no tables or informal finiteness assumption. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
variable {k n m : ℕ} {T : Stock}

theorem AtLeast.zero (k : ℕ) : AtLeast k 0 :=
  ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem stops (k : ℕ) : ∃ n : ℕ, ¬ AtLeast k (n+1) := by
  refine ⟨(budget k).choose (H k-1),?_⟩
  intro g
  have z := g.upper
  obtain ⟨_,p,_⟩ := g
  have t := p 0
  have h : 1 ≤ H k := t.2.2.2 ▸ card_pos.mpr t.1.1
  have := Nat.mul_le_mul_left ((budget k).choose (H k-1)+1) h
  omega

noncomputable def N (k : ℕ) := Nat.find (stops k)

theorem N_attained (k : ℕ) : AtLeast k (N k) := by
  by_contra h
  have t : 0 < N k := Nat.pos_of_ne_zero (fun e => h (e.symm ▸ AtLeast.zero k))
  have x : ¬AtLeast k (N k-1+1) := by rwa [Nat.sub_add_cancel t]
  exact Nat.find_min (stops k) (show N k-1 < N k by omega) x

theorem N_iff : n ≤ N k ↔ AtLeast k n := by
  refine ⟨(N_attained k).mono,fun h => ?_⟩
  by_contra! t
  exact Nat.find_spec (stops k) (h.mono t)

theorem N_bound (k : ℕ) : N k * H k ≤ (budget k).choose (H k-1) := (N_attained k).upper

theorem N_positive (v : 1 ≤ k) : 1 ≤ N k := by
  obtain ⟨A,x,y,z,g⟩ := (graph_minimum v).1
  exact N_iff.mpr ⟨fun _ => A,fun _ => ⟨y,z,g,x⟩,fun _ _ _ => Subsingleton.elim _ _⟩

theorem Catalogue.number (h : Catalogue T k n) : N k=n := by
  rw [← h.1]
  apply le_antisymm
  · obtain ⟨f,w,t⟩ := N_attained k
    choose u v using fun i => ((h.2.2 _).mp (w i)).exists
    have j : Function.Injective u := by
      intro i j b
      have c := v i
      rw [b] at c
      exact t _ _ (c.symm.trans (v j))
    simpa using Fintype.card_le_of_injective u j
  apply N_iff.mpr
  have p (i) := h.2.1 _ (List.get_mem T i)
  refine ⟨fun i => (T.get i).toFinset,p,?_⟩
  intro i j c
  exact ((h.2.2 _).mp (p j)).unique c (Congruent.refl _)

theorem N_complete (k : ℕ) : ∃ f : Fin (N k) → Finset Pt,
    (∀ i, Optimal (f i) k) ∧ ∀ A, Optimal A k ↔ ∃! i, Congruent (f i) A := by
  obtain ⟨f,a,b⟩ := N_attained k
  refine ⟨f,a,fun A => ⟨fun g => ?_,?_⟩⟩
  · by_cases t : ∃ i, Congruent (f i) A
    · obtain ⟨i,c⟩ := t
      exact ⟨i,c,fun j e => b j i (e.trans c.symm)⟩
    exfalso
    apply Nat.find_spec (stops k)
    refine ⟨Fin.cons A f,?_,?_⟩
    · exact Fin.cases g (fun i => a i)
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun _ => trivial
    · exact fun e => False.elim (t ⟨_,e.symm⟩)
    · exact fun e => False.elim (t ⟨_,e⟩)
    · exact fun e => congrArg Fin.succ (b _ _ e)
  rintro ⟨i,c,_⟩
  exact c.convey (a i)

end Hex.Honey.Grow
