import CellChoose

/-! From a witness in the original network to a cover of all other
contacts avoiding the two ends. No disjoint-path assumption. -/
namespace Screening.Cells
open Finset Layers Layers.Seat

variable {σ : Type} [DecidableEq σ] {D : Layers.Net σ} {M : Finset σ}
    {f g : σ → σ} {K : ℕ}

def replaceMiddle (D : Layers.Net σ) (f g : σ → σ) (i z : σ) : σ :=
  if D.col z = middle then (if f z = i then g z else f z) else z

theorem selection_budget (h : Chosen D M K f g) (I : Finset σ) :
    Avoids I (support M f g) (fun i j => (groupAt M f g i j).card) K := by
  intro i _ j hj
  obtain ⟨y,m,a,b⟩ := support_iff.mp hj
  obtain ⟨T,lim,hit,first,last⟩ := (h y m).2
  rw [a] at first
  rw [b] at last
  let G := groupAt M f g i j
  have sub : G ⊆ T := group_forced h hit first last
  let W := (T \ G).image (replaceMiddle D f g i)
  let P := W.filter fun z => D.col z = left ∧ z ≠ i
  let Q := W.filter fun z => D.col z = right ∧ z ≠ j
  have place {z : σ} (mz : z ∈ T) (nz : z ∉ G) :
      replaceMiddle D f g i z ∈ W := mem_image_of_mem _ (mem_sdiff.mpr ⟨mz,nz⟩)
  have off {z : σ} (hz : D.col z ≠ middle) : z ∉ G :=
    fun mz => hz (D.valid (h z (group_iff.mp mz).1).1).2.1
  refine ⟨P,Q,by simp [P],by simp [Q],?_,?_⟩
  · have dis : Disjoint P Q := by
      refine disjoint_left.mpr ?_
      intro z l r
      have v := (mem_filter.mp l).2.1
      have w := (mem_filter.mp r).2.1
      rw [v] at w
      contradiction
    have t : P.card+Q.card ≤ (T \ G).card := by
      rw [← card_union_of_disjoint dis]
      exact (card_le_card (show P ∪ Q ⊆ W from
        union_subset (filter_subset _ _) (filter_subset _ _))).trans card_image_le
    have s := card_sdiff_add_card_eq_card sub
    change G.card + P.card + Q.card ≤ K
    omega
  intro x _ z hz ne
  obtain ⟨w,mw,fst,snd⟩ := support_iff.mp hz
  have route := (h w mw).1
  rw [fst,snd] at route
  obtain ⟨l,c,r⟩ := D.valid route
  rcases hit route with v|v|v
  · have u : D.col x ≠ middle := by rw [l]; decide
    have xp : x ∈ W := by simpa [replaceMiddle,u] using place v (off u)
    exact .inl (mem_filter.mpr ⟨xp,l,fun e => first (e ▸ v)⟩)
  · have u : w ∉ G := by
      intro q
      obtain ⟨_,first',last'⟩ := group_iff.mp q
      rcases ne with e|e
      · exact e (fst.symm.trans first')
      exact e (snd.symm.trans last')
    have w' := place v u
    by_cases eq : x = i
    · have vq : z ∈ W := by simpa [replaceMiddle,c,fst,snd,eq] using w'
      exact .inr (mem_filter.mpr ⟨vq,r,ne.resolve_left (not_not.mpr eq)⟩)
    have vp : x ∈ W := by simpa [replaceMiddle,c,fst,eq] using w'
    exact .inl (mem_filter.mpr ⟨vp,l,eq⟩)
  have u : D.col z ≠ middle := by rw [r]; decide
  have zq : z ∈ W := by simpa [replaceMiddle,u] using place v (off u)
  exact .inr (mem_filter.mpr ⟨zq,r,fun e => last (e ▸ v)⟩)

theorem chosen_bound (h : Chosen D M K f g) (I U : Finset σ)
    (first : ∀ y ∈ M, f y ∈ I) (last : ∀ y ∈ M, g y ∈ U)
    (s : rowCondition I (support M f g)) : M.card ≤ grid I.card U.card K := by
  rw [total_groups first g]
  apply contact_budget (selection_budget h I) s
  intro i _
  refine card_le_card ?_
  intro j hj
  obtain ⟨y,m,_,rfl⟩ := support_iff.mp hj
  exact last y m

end Screening.Cells
