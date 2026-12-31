import RouteSharp

/-! Minimal cuts, relevant variables and the protected-route test. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

theorem Blocks.more (h : Blocks D T) (a : T ⊆ U) : Blocks D U := by
  intro x y z p
  exact (h p).imp (fun u => a u) (fun m => m.imp (fun u => a u) (fun u => a u))

variable [DecidableEq σ]

def Irred (D : Net σ) (T : Finset σ) := Blocks D T ∧ ∀ e ∈ T, ¬Blocks D (T.erase e)

theorem Blocks.thin (h : Blocks D T) : ∃ N ⊆ T, Irred D N := by
  classical
  let S := T.powerset.filter (Blocks D)
  have mem (A) : A ∈ S ↔ A ⊆ T ∧ Blocks D A := by simp [S]
  obtain ⟨N,m,v⟩ := S.exists_min_image card ⟨T,(mem _).mpr ⟨Subset.refl _,h⟩⟩
  obtain ⟨a,b⟩ := (mem _).mp m
  refine ⟨N,a,b,?_⟩
  intro e u c
  exact (card_erase_lt_of_mem u).not_ge (v _ ((mem _).mpr ⟨(erase_subset _ _).trans a,c⟩))

theorem pivotal_iff_irred : Pivotal D K e ↔ ∃ N : Finset σ, Irred D N ∧ N.card ≤ K ∧ e ∈ N := by
  constructor
  · rintro ⟨T,m,h,b⟩
    obtain ⟨N,s,p⟩ := h.thin
    refine ⟨N,p,(card_le_card s).trans m,?_⟩
    by_contra q
    apply b
    apply p.1.more
    intro a ma
    exact mem_erase.mpr ⟨fun eq => q (eq ▸ ma),s ma⟩
  rintro ⟨N,h,b,m⟩
  exact ⟨N,b,h.1,h.2 _ m⟩

def Determines (D : Net σ) (K : ℕ) (U : Finset σ) :=
  ∀ T : Finset σ, T.card ≤ K → (Blocks D T ↔ Blocks D (T ∩ U))

theorem determines_iff [Fintype σ] : Determines D K U ↔ votes D K ⊆ U := by
  constructor
  · intro h e m
    obtain ⟨T,s,p,q⟩ := mem_votes.mp m
    by_contra n
    apply q
    apply ((h T s).mp p).more
    intro d t
    obtain ⟨u,v⟩ := mem_inter.mp t
    exact mem_erase.mpr ⟨fun eq => n (eq ▸ v),u⟩
  intro h T s
  refine ⟨?_,fun t => t.more inter_subset_left⟩
  intro b
  obtain ⟨N,a,p⟩ := b.thin
  apply p.1.more
  intro e m
  exact mem_inter.mpr ⟨a m,h (mem_votes.mpr ⟨N,(card_le_card a).trans s,p.1,p.2 e m⟩)⟩

/-- Remove e, forbid deletion of all other vertices of a selected route.
The remaining network has to be hit by T. -/
def Protected (D : Net σ) (e : σ) (T : Finset σ) :=
  (∃ a b c, D.route a b c ∧ (a = e ∨ b = e ∨ c = e) ∧ a ∉ T ∧ b ∉ T ∧ c ∉ T) ∧
  ∀ ⦃x y z⦄, D.route x y z → x ≠ e → y ≠ e → z ≠ e → x ∈ T ∨ y ∈ T ∨ z ∈ T

theorem pivotal_iff_protect :
    Pivotal D K e ↔ ∃ T : Finset σ, T.card + 1 ≤ K ∧ Protected D e T := by
  constructor
  · intro h
    obtain ⟨N,m,p,q,y⟩ := h.witness
    obtain ⟨a,b,c,r,s,t,u⟩ := miss q
    refine ⟨N.erase e,(card_erase_add_one y).le.trans m,⟨a,b,c,r,?_,s,t,u⟩,?_⟩
    · by_contra n
      push Not at n
      rcases p r with v|v|v
      · exact s (mem_erase.mpr ⟨n.1,v⟩)
      · exact t (mem_erase.mpr ⟨n.2.1,v⟩)
      exact u (mem_erase.mpr ⟨n.2.2,v⟩)
    intro i j k a' i' j' k'
    exact (p a').imp (fun v => mem_erase.mpr ⟨i',v⟩)
      (fun z => z.imp (fun v => mem_erase.mpr ⟨j',v⟩) (fun v => mem_erase.mpr ⟨k',v⟩))
  rintro ⟨T,m,⟨a,b,c,r,_,s,t,u⟩,p⟩
  have cut : Blocks D (insert e T) := by
    intro i j k a'
    simp only [mem_insert]
    by_cases i' : i = e
    · exact .inl (.inl i')
    by_cases j' : j = e
    · exact .inr (.inl (.inl j'))
    by_cases k' : k = e
    · exact .inr (.inr (.inl k'))
    exact (p a' i' j' k').imp Or.inr (fun z => z.imp Or.inr Or.inr)
  have claim (x) (v : x ∉ T) : x = e ∨ x ∉ insert e T := by
    by_cases eq : x = e
    · exact .inl eq
    exact .inr (fun y => v ((mem_insert.mp y).resolve_left eq))
  exact pivotal_of r cut ((card_insert_le e T).trans m) (claim _ s) (claim _ t) (claim _ u)

end Screening.Layers
