import ArcReach

/-! Two rooted forests suffice for all essential internal arcs. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}

variable {r : ι → ι}

theorem Roots.expand [DecidableEq ι] (h : Roots E V f g r) (a : InRange E V f g)
    (S : Finset ι) (ini : V.image r ⊆ S) (m : x ∈ V) (out : x ∉ S) :
    ∃ e ∈ E, f e ∈ S ∧ g e ∉ S ∧ r (f e) = r (g e) := by
  by_contra b
  let P := fun u => Walk E f g x u ∧ (Walk E f g u x → u ∈ S)
  have c : ∀ e ∈ E, P (f e) → P (g e) := by
    rintro e he ⟨u,v⟩
    have w : Walk E f g (f e) (g e) := Walk.arc he
    refine ⟨u.trans w,fun t => ?_⟩
    by_contra d
    exact b ⟨e,he,v (w.trans t),d,
      h.same _ (a e he).1 _ (a e he).2 ⟨w,t.trans u⟩⟩
  have p : P (r x) := ⟨(h.tie x m).1,fun _ => ini (mem_image_of_mem _ m)⟩
  exact out (((h.tie x m).2 P c p).2 (Walk.self x))

theorem Roots.forest [DecidableEq ι] (h : Roots E V f g r) (a : InRange E V f g) :
    ∃ F ⊆ E, F.card + (V.image r).card ≤ V.card ∧ ∀ x ∈ V, Walk F f g (r x) x := by
  classical
  let Q := V.image r
  have aux (n : ℕ) (S : Finset ι) (F : Finset σ)
      (ini : Q ⊆ S) (sv : S ⊆ V) (fe : F ⊆ E)
      (b : F.card + Q.card ≤ S.card) (dec : V.card ≤ S.card + n)
      (p : ∀ i ∈ S, Walk F f g (r i) i) :
      ∃ G ⊆ E, G.card + Q.card ≤ V.card ∧ ∀ x ∈ V, Walk G f g (r x) x := by
    induction n generalizing S F with
    | zero =>
      have eq := eq_of_subset_of_card_le sv (by omega)
      rw [← eq]
      exact ⟨F,fe,b,p⟩
    | succ n ih =>
      by_cases sub : V ⊆ S
      · exact ⟨F,fe,b.trans (card_le_card sv),fun i hi => p i (sub hi)⟩
      obtain ⟨x,m,nm⟩ := not_subset.mp sub
      obtain ⟨e,me,u,v,w⟩ := h.expand a S ini m nm
      have hs := card_insert_of_notMem v
      have hf := card_insert_le e F
      refine ih (insert (g e) S) (insert e F)
        (ini.trans (subset_insert _ _)) (insert_subset (a _ me).2 sv)
        (insert_subset me fe) (by omega) (by omega) ?_
      intro i hi
      rcases mem_insert.mp hi with eq|j
      · subst i
        rw [← w]
        exact ((p _ u).mono (subset_insert e F)).trans (Walk.arc (mem_insert_self _ _))
      exact (p _ j).mono (subset_insert _ _)
  refine aux V.card Q ∅ (Subset.refl Q) ?_ (empty_subset _) (by simp) (by omega) ?_
  · intro i hi
    obtain ⟨x,m,rfl⟩ := mem_image.mp hi
    exact h.mem x m
  intro i hi
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  rw [h.idem m]
  exact Walk.self _

theorem Roots.internal [DecidableEq ι] [DecidableEq σ] (h : Roots E V f g r)
    (a : InRange E V f g) (b : Needed E f g) :
    (E.filter (fun e => r (f e) = r (g e))).card + 2*(V.image r).card ≤ 2*V.card := by
  obtain ⟨F,fe,cf,p⟩ := h.forest a
  obtain ⟨G,ge,cg,q⟩ := h.flip.forest (fun e m => (a e m).symm)
  have sub : E.filter (fun e => r (f e) = r (g e)) ⊆ F ∪ G := by
    intro e m
    obtain ⟨me,w⟩ := mem_filter.mp m
    by_contra c
    have fs : F ⊆ E.erase e := by
      intro i u
      exact mem_erase.mpr ⟨fun eq => c (mem_union.mpr (Or.inl (eq ▸ u))),fe u⟩
    have gs : G ⊆ E.erase e := by
      intro i u
      exact mem_erase.mpr ⟨fun eq => c (mem_union.mpr (Or.inr (eq ▸ u))),ge u⟩
    have u := (q _ (a _ me).1).flip
    rw [w] at u
    exact b e me ((u.mono gs).trans ((p _ (a _ me).2).mono fs))
  have cd := (card_le_card sub).trans (card_union_le F G)
  omega

end Screening.Layers
