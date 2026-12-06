import Std

namespace EditCode.Search

/-- A search node is allowed at most `fuel` successive pivot removals.
Both children lose the pivot, including the branch that keeps it in the clique. -/
def containsClique {α : Type} (edge : α → α → Bool) : Nat → Nat → List α → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, k + 1, x :: xs =>
    if xs.length < k then false else
      containsClique edge fuel k (xs.filter (edge x)) ||
        containsClique edge fuel (k + 1) xs

/-- Removing any specified vertex from a clique leaves a clique of neighbors.
The vertex may occur anywhere in the witness, regardless of the pivot order. -/
theorem remove_vertex {α : Type} {R : α → α → Prop}
    (sym : ∀ {a b}, R a b → R b a) {x : α} {c : List α}
    (hc : c.Pairwise R) (hx : x ∈ c) :
    ∃ r : List α, r.length + 1 = c.length ∧ r.Pairwise R ∧
      ∀ y ∈ r, y ∈ c ∧ R x y := by
  classical
  induction c with
  | nil => simp at hx
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hc
    by_cases h : x = a
    · subst a
      exact ⟨t, rfl, ht, fun y hy => ⟨List.mem_cons_of_mem x hy, ha y hy⟩⟩
    · have hx' := (List.mem_cons.mp hx).resolve_left h
      obtain ⟨r, hlen, hr, hmem⟩ := ih ht hx'
      refine ⟨a :: r, by simp [hlen], ?_, ?_⟩
      · exact List.pairwise_cons.mpr ⟨fun y hy => ha y (hmem y hy).1, hr⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hya | hyr
        · subst y
          exact ⟨List.mem_cons_self, sym (ha x hx')⟩
        · exact ⟨List.mem_cons_of_mem a (hmem y hyr).1, (hmem y hyr).2⟩

theorem tail_contains {α : Type} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) {x y : α} {xs : List α}
    (hmem : y ∈ x :: xs) (hxy : R x y) : y ∈ xs := by
  rcases List.mem_cons.mp hmem with h | h
  · subst y
    exact False.elim (irr x hxy)
  · exact h

/-- The cardinality pruning rule is valid even for an arbitrarily ordered witness. -/
theorem length_le_pool {α : Type} {R : α → α → Prop}
    (sym : ∀ {a b}, R a b → R b a) (irr : ∀ x, ¬ R x x)
    {c pool : List α} (hc : c.Pairwise R) (hin : ∀ y ∈ c, y ∈ pool) :
    c.length ≤ pool.length := by
  classical
  induction pool generalizing c with
  | nil =>
    cases c with
    | nil => simp
    | cons y ys => exact False.elim (List.not_mem_nil (hin y List.mem_cons_self))
  | cons x xs ih =>
    by_cases hx : x ∈ c
    · obtain ⟨r, hlen, hr, hmem⟩ := remove_vertex sym hc hx
      have bound := ih hr (fun y hy =>
        tail_contains irr (hin y (hmem y hy).1) (hmem y hy).2)
      simp only [List.length_cons]
      omega
    · have bound := ih hc (fun y hy => (List.mem_cons.mp (hin y hy)).resolve_left
            (fun h => hx (h ▸ hy)))
      simp only [List.length_cons]
      omega

/-- Every mathematical clique of size at least `k` is detected.
The list indexing a witness can be in any order. -/
theorem containsClique_complete {α : Type} (edge : α → α → Bool)
    (sym : ∀ {a b}, edge a b = true → edge b a = true)
    (irr : ∀ x, edge x x = false)
    {fuel k : Nat} {pool c : List α}
    (hf : pool.length ≤ fuel) (hc : c.Pairwise (fun a b => edge a b = true))
    (hin : ∀ x ∈ c, x ∈ pool) (hk : k ≤ c.length) :
    containsClique edge fuel k pool = true := by
  classical
  have hirr : ∀ x, ¬ edge x x = true := fun x => by simp [irr]
  have hcapacity := length_le_pool (R := fun a b => edge a b = true) sym hirr hc hin
  induction fuel generalizing k pool c with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases pool with
      | nil => simp only [List.length_nil] at hcapacity; omega
      | cons x xs =>
        simp only [List.length_cons] at hf hcapacity
        have hshort : ¬ xs.length < k := by omega
        have ht : xs.length ≤ n := by omega
        by_cases hx : x ∈ c
        · obtain ⟨r, hlen, hr, hmem⟩ := remove_vertex (R := fun a b => edge a b = true) sym hc hx
          have hsub : ∀ y ∈ r, y ∈ xs.filter (edge x) := by
            intro y hy
            have p := hmem y hy
            exact List.mem_filter.mpr ⟨tail_contains (R := fun a b => edge a b = true) hirr (hin y p.1) p.2, p.2⟩
          have hfiltered : (xs.filter (edge x)).length ≤ n :=
            Nat.le_trans (List.length_filter_le ..) ht
          have yes := ih hfiltered hr hsub (show k ≤ r.length by omega)
            (length_le_pool (R := fun a b => edge a b = true) sym hirr hr hsub)
          simp [containsClique, hshort, yes]
        · have hsub : ∀ y ∈ c, y ∈ xs := fun y hy =>
            (List.mem_cons.mp (hin y hy)).resolve_left (fun h => hx (h ▸ hy))
          have yes := ih ht hc hsub hk (length_le_pool (R := fun a b => edge a b = true) sym hirr hc hsub)
          simp [containsClique, hshort, yes]

theorem upper_of_search_false {α : Type} (edge : α → α → Bool)
    (sym : ∀ {a b}, edge a b = true → edge b a = true)
    (irr : ∀ x, edge x x = false) (pool : List α) (bound : Nat)
    (checked : containsClique edge pool.length (bound+1) pool = false)
    {c : List α} (hc : c.Pairwise (fun a b => edge a b = true))
    (hin : ∀ x ∈ c, x ∈ pool) : c.length ≤ bound := by
  apply Nat.le_of_not_gt
  intro bad
  have yes := containsClique_complete edge sym irr (Nat.le_refl _) hc hin
    (show bound+1 ≤ c.length by omega)
  simp [checked] at yes

/-- A positive result reconstructs an actual witness; this direction needs
neither symmetry nor irreflexivity, and holds even with truncated fuel. -/
theorem containsClique_sound {α : Type} (edge : α → α → Bool)
    {fuel k : Nat} {pool : List α} (h : containsClique edge fuel k pool = true) :
    ∃ c : List α, c.length = k ∧ c.Pairwise (fun a b => edge a b = true) ∧
      ∀ x ∈ c, x ∈ pool := by
  induction fuel generalizing k pool with
  | zero =>
    cases k with
    | zero => exact ⟨[], rfl, .nil, by simp⟩
    | succ k => simp [containsClique] at h
  | succ n ih =>
    cases k with
    | zero => exact ⟨[], rfl, .nil, by simp⟩
    | succ k =>
      cases pool with
      | nil => simp [containsClique] at h
      | cons a xs =>
        by_cases hshort : xs.length < k
        · simp [containsClique, hshort] at h
        · simp only [containsClique, if_neg hshort, Bool.or_eq_true] at h
          rcases h with h | h
          · obtain ⟨c, hlen, hc, hin⟩ := ih h
            refine ⟨a :: c, by simp [hlen], ?_, ?_⟩
            · exact List.pairwise_cons.mpr ⟨fun y hy => (List.mem_filter.mp (hin y hy)).2, hc⟩
            · intro y hy
              rcases List.mem_cons.mp hy with he | hm
              · exact List.mem_cons.mpr (Or.inl he)
              · exact List.mem_cons_of_mem a (List.mem_filter.mp (hin y hm)).1
          · obtain ⟨c, hlen, hc, hin⟩ := ih h
            exact ⟨c, hlen, hc, fun y hy => List.mem_cons_of_mem a (hin y hy)⟩

end EditCode.Search
