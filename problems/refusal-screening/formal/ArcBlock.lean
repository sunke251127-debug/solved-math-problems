import ArcFault

/-! One indispensable copy forces all its siblings to fail. Any other failed
arc that matters can be charged to an internal vertex on that detour. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
  {E H J : Finset σ} {X Y : Finset ι} {f g : σ → ι} {e d : σ} {r : ℕ}

def copies (H : Finset σ) (f g : σ → ι) (e : σ) :=
  H.filter fun d => f d = f e ∧ g d = g e

def blockOther (H : Finset σ) (f g : σ → ι) (e : σ) (X : Finset ι) : Prop :=
  f e ∉ X ∧ g e ∉ X ∧ ¬ Walk (leftArcs H f g X (copies H f g e)) f g (f e) (g e)

def sideVertex (f g : σ → ι) (e d : σ) : ι :=
  if f d = f e then g d else f d

def extra (f g : σ → ι) (e : σ) (A : Finset σ) : Finset ι :=
  (A.image (sideVertex f g e)).filter (fun x => x ≠ f e ∧ x ≠ g e)

omit [DecidableEq σ] in
theorem copy_mem (m : e ∈ H) : e ∈ copies H f g e := mem_filter.mpr ⟨m,rfl,rfl⟩

theorem forced_copies (i : e ∈ leftArcs H f g X J)
    (w : ¬ Walk (leftArcs (H.erase e) f g X J) f g (f e) (g e)) :
    (copies H f g e).erase e ⊆ J := by
  intro d hd
  by_contra missed
  obtain ⟨ne,u⟩ := mem_erase.mp hd
  obtain ⟨m,a,b⟩ := mem_filter.mp u
  obtain ⟨_,l,k,_⟩ := mem_filter.mp i
  apply w
  rw [←a,←b]
  exact Walk.arc (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,m⟩,a.symm ▸ l,b.symm ▸ k,missed⟩)

theorem replace_faults (i : e ∈ leftArcs H f g X J)
    (w : ¬ Walk (leftArcs (H.erase e) f g X J) f g (f e) (g e)) :
    blockOther H f g e (X ∪ extra f g e (J \ (copies H f g e).erase e)) := by
  obtain ⟨_,l,k,_⟩ := mem_filter.mp i
  let A := J \ (copies H f g e).erase e
  let S := Walk (leftArcs (H.erase e) f g X J) f g (f e)
  refine ⟨by simp [extra,l],by simp [extra,k],?_⟩
  intro walk
  refine w (walk S ?_ (Walk.self _))
  intro d md p
  obtain ⟨m,a,b,c⟩ := mem_filter.mp md
  have nd : d ≠ e := by
    intro eq
    subst d
    exact c (copy_mem m)
  by_cases b1 : g d = f e
  · rw [b1]; exact Walk.self _
  have b2 : f d ≠ g e := by
    intro eq
    exact w (eq ▸ p)
  have cl : d ∉ J := by
    intro hit
    have used : d ∈ A := mem_sdiff.mpr ⟨hit,fun z => c (mem_erase.mp z).2⟩
    have mark : sideVertex f g e d ∈ A.image (sideVertex f g e) := mem_image_of_mem _ used
    by_cases op : f d = f e
    · have z : g d ≠ g e := fun eq => c (mem_filter.mpr ⟨m,op,eq⟩)
      rw [sideVertex,if_pos op] at mark
      exact b (mem_union_right _ (mem_filter.mpr ⟨mark,b1,z⟩))
    rw [sideVertex,if_neg op] at mark
    exact a (mem_union_right _ (mem_filter.mpr ⟨mark,op,b2⟩))
  exact Walk.trans p (Walk.arc (mem_filter.mpr
    ⟨mem_erase.mpr ⟨nd,m⟩,fun z => a (mem_union_left _ z),fun z => b (mem_union_left _ z),cl⟩))

theorem LocalNeed.blocker (a : LocalNeed H f g r e) :
    ∃ Y, blockOther H f g e Y ∧ (copies H f g e).card + Y.card ≤ r+1 := by
  obtain ⟨X,J,q,i,w⟩ := a
  refine ⟨_,replace_faults i w,?_⟩
  let A := J \ (copies H f g e).erase e
  have h1 : A.card + ((copies H f g e).erase e).card = J.card :=
    card_sdiff_add_card_eq_card (forced_copies i w)
  have h2 := card_erase_add_one (copy_mem (f := f) (g := g) (mem_filter.mp i).1)
  have h3 : (extra f g e A).card ≤ A.card := (card_filter_le _ _).trans card_image_le
  have h4 := card_union_le X (extra f g e A)
  change (copies H f g e).card + (X ∪ extra f g e A).card ≤ _
  omega

end Screening.Layers
