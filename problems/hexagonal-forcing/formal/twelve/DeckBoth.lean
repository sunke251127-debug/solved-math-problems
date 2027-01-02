import DeckDual

/-! Inclusion-minimal resolving sets and the dual minimal sets of unavailable positions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}

def Protected (F : Tests) (u : List ℕ) := ∀ x ∈ u, ∃ e ∈ F, ∀ j ∈ e, j ∈ u → j=x

def GoodRows (F C : Tests) := ∀ u ∈ C,
  u.Nodup ∧ (album.map (probe u)).Nodup ∧ Protected F u

instance (F C : Tests) : Decidable (GoodRows F C) := by
  unfold GoodRows Protected
  infer_instance

theorem GoodRows.append {B : Tests} (a : GoodRows F C) (b : GoodRows F B) :
    GoodRows F (C++B) := by
  intro r h
  exact (List.mem_append.mp h).elim (a _) (b _)

def NoSmaller (F : Tests) :=
  ∀ u ∈ F, u.Nodup ∧ ∀ v ∈ F, (∀ m ∈ v, m ∈ u) → v=u

instance (F : Tests) : Decidable (NoSmaller F) := by unfold NoSmaller; infer_instance

structure Dual (F C : Tests) : Prop where
  needed : ∀ {s}, Resolves s → Meets s F
  split : ∀ {s}, Meets s F → Contained s C
  checked : GoodRows F C
  proper : NoSmaller F

theorem Dual.of_diagram {U V : Bundle} {e : List Trial} {a : Diagram}
    (r : ∀ x ∈ e, Sound [] x) (b : demands e=U.flatten)
    (d : a.run U V [] []=true) (h : GoodRows U.flatten V.flatten)
    (w : NoSmaller U.flatten) : Dual U.flatten V.flatten := by
  refine ⟨?_,fun q => covered d q,h,w⟩
  intro s f
  rw [← b]
  exact meets_all (necessary f) (by simp [Avoids]) r

variable (p : Dual F C)
include p

theorem Dual.resolving : Resolves s ↔ Contained s C := by
  refine ⟨fun h => p.split (p.needed h),?_⟩
  rintro ⟨u,h,a⟩
  exact resolves_up (resolves_of_nodup (p.checked u h).2.1)
    (fun _ v => a _ (List.mem_toFinset.mp v))

theorem Dual.clauses : Resolves s ↔ Meets s F :=
  ⟨p.needed,fun h => p.resolving.mpr (p.split h)⟩

theorem Dual.min_resolving : Minimal Resolves s ↔ ∃ u ∈ C, s=u.toFinset := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,h,w⟩ := p.resolving.mp a
    exact ⟨u,h,(b _ (resolves_of_nodup (p.checked _ h).2.1)
      (fun _ e => w _ (List.mem_toFinset.mp e))).symm⟩
  rintro ⟨u,h,rfl⟩
  refine ⟨resolves_of_nodup (p.checked _ h).2.1,?_⟩
  intro t w e
  apply Finset.Subset.antisymm e
  intro x m
  obtain ⟨z,r,q⟩ := (p.checked _ h).2.2 x (List.mem_toFinset.mp m)
  obtain ⟨i,j,k⟩ := p.needed w z r
  exact q i j (List.mem_toFinset.mp (e k)) ▸ k

theorem Dual.blocking : Blocks s ↔ Contained s F := by
  constructor
  · intro g
    by_contra h
    apply g
    let t := F.flatten.toFinset \ s
    refine ⟨t,p.clauses.mpr ?_,Finset.disjoint_left.mpr (fun _ e b => (mem_sdiff.mp b).2 e)⟩
    intro u a
    by_contra! z
    exact h ⟨u,a,fun i c => by
      by_contra l
      exact z i c (mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨u,a,c⟩),l⟩)⟩
  rintro ⟨u,a,b⟩ ⟨t,h,q⟩
  obtain ⟨i,m,x⟩ := p.needed h u a
  exact Finset.disjoint_left.mp q (b _ m) x

theorem Dual.min_blocking : Minimal Blocks s ↔ ∃ u ∈ F, s=u.toFinset := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,h,w⟩ := p.blocking.mp a
    exact ⟨u,h,(b _ (p.blocking.mpr ⟨_,h,fun _ e => List.mem_toFinset.mpr e⟩)
      (fun _ e => w _ (List.mem_toFinset.mp e))).symm⟩
  rintro ⟨u,h,rfl⟩
  refine ⟨p.blocking.mpr ⟨u,h,fun _ e => List.mem_toFinset.mpr e⟩,?_⟩
  intro t w e
  obtain ⟨v,a,b⟩ := p.blocking.mp w
  have z := (p.proper _ h).2 v a (fun _ c => List.mem_toFinset.mp (e (b _ c)))
  subst v
  exact Finset.Subset.antisymm e (fun _ c => b _ (List.mem_toFinset.mp c))

omit p

end Books.Sections.Panels

end Hex.Honey
