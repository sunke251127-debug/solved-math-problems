import ArcReach

/-! Preservation of all ordered pairs under mixed vertex and arc faults.
Arc labels in E may share their ordered endpoints. A missing label may fail
with no effect. A minimal preserver need not have minimum cardinality. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
  {E H J : Finset σ} {X Y : Finset ι} {f g : σ → ι} {e d : σ} {r : ℕ}

def leftArcs (H : Finset σ) (f g : σ → ι) (X : Finset ι) (J : Finset σ) :=
  H.filter fun d => f d ∉ X ∧ g d ∉ X ∧ d ∉ J

def Keeps (E H : Finset σ) (f g : σ → ι) (r : ℕ) : Prop :=
  ∀ (X : Finset ι) (J : Finset σ), X.card + J.card ≤ r →
    ∀ x ∉ X, ∀ y ∉ X, Walk (leftArcs E f g X J) f g x y →
      Walk (leftArcs H f g X J) f g x y

def MinimalKeep (E H : Finset σ) (f g : σ → ι) (r : ℕ) : Prop :=
  H ⊆ E ∧ Keeps E H f g r ∧ ∀ B, B ⊂ H → ¬Keeps E B f g r

def LocalNeed (H : Finset σ) (f g : σ → ι) (r : ℕ) (e : σ) : Prop :=
  ∃ (X : Finset ι) (J : Finset σ), X.card + J.card ≤ r ∧ e ∈ leftArcs H f g X J ∧
    ¬ Walk (leftArcs (H.erase e) f g X J) f g (f e) (g e)

theorem left_mono (h : H ⊆ E) : leftArcs H f g X J ⊆ leftArcs E f g X J :=
  fun _ i => mem_filter.mpr ⟨h (mem_filter.mp i).1,(mem_filter.mp i).2⟩

theorem replace_walk (h : ¬ LocalNeed H f g r e) (q : X.card + J.card ≤ r)
    {x y : ι} (p : Walk (leftArcs H f g X J) f g x y) :
    Walk (leftArcs (H.erase e) f g X J) f g x y := by
  intro S c
  apply p
  intro a i
  by_cases t : a=e
  · subst a
    have w : Walk (leftArcs (H.erase e) f g X J) f g (f e) (g e) := by
      by_contra u
      exact h ⟨X,J,q,i,u⟩
    exact w S c
  obtain ⟨m,d⟩ := mem_filter.mp i
  exact c _ (mem_filter.mpr ⟨mem_erase.mpr ⟨t,m⟩,d⟩)

theorem MinimalKeep.local_need (a : MinimalKeep E H f g r) (i : e ∈ H) :
    LocalNeed H f g r e := by
  by_contra h
  apply a.2.2 _ (erase_ssubset i)
  intro X J q x hx y hy p
  exact replace_walk h q (a.2.1 X J q x hx y hy p)

theorem local_minimal (a : H ⊆ E) (p : Keeps E H f g r)
    (u : ∀ e ∈ H, LocalNeed H f g r e) : MinimalKeep E H f g r := by
  refine ⟨a,p,?_⟩
  intro B small k
  obtain ⟨b,hb,bn⟩ := not_subset.mp small.2
  obtain ⟨X,J,q,i,w⟩ := u b hb
  have z : B ⊆ H.erase b := by
    intro j d
    exact mem_erase.mpr ⟨fun t => bn (t ▸ d),small.1 d⟩
  obtain ⟨_,l,v,_⟩ := mem_filter.mp i
  exact w ((k X J q _ l _ v (Walk.arc (left_mono a i))).mono (left_mono z))

theorem self_minimal :
    MinimalKeep E E f g r ↔ ∀ e ∈ E, LocalNeed E f g r e := by
  exact ⟨fun a _ i => a.local_need i,
    local_minimal (Subset.refl _) (fun _ _ _ _ _ _ _ w => w)⟩

end Screening.Layers
