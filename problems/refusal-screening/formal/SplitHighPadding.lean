import SplitHighGraph
import SplitRigidity
import Mathlib.Data.Fintype.EquivFin

/-! Reduction to a tagged family of triples without losing any vertices. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane Screening.Split.Ordering Screening.Split.Recovery
variable {α : Type} [LinearOrder α] {T S e f X : Finset α} {a b x y : α}
variable {H G A E : Fam α} {I : Finset α → Finset α} {z : Finset α → α}
variable {t s c K : ℕ} {m : Finset α → ℕ}


/-- Every original point has three copies. The projection of a padded
edge stays in its original edge, even if padding labels are reused. -/
theorem inflate [Fintype α] (r : Ranked G 3) (q : Minimum G T)
    (tag : Tagged G K) (short : ∃ e ∈ G, e.card < 3) :
    ∃ n : ℕ, ∃ F : Fam (Fin n), ∃ R : Finset (Fin n),
      Minimum F R ∧ R.card=T.card ∧ Tagged F K ∧ (∀ e ∈ F, e.card=3) ∧
      (supp G).card < (supp F).card := by
  classical
  let n := Fintype.card (α × Fin 3)
  let b : (α × Fin 3) ≃ Fin n := Fintype.equivFin _
  let incl := fun x : α => b (x,0)
  let back := fun y : Fin n => (b.symm y).1
  have inv (x : α) : back (incl x)=x := by simp [back,incl]
  have inj : Function.Injective incl := Function.LeftInverse.injective inv
  have pad : ∀ e ∈ G, ∃ V : Finset (Fin n), V.card=3 ∧ e.image incl ⊆ V ∧
      ∀ y ∈ V, back y ∈ e := by
    intro e p
    let X := (univ : Finset (Fin n)).filter (fun y => back y ∈ e)
    have sub : e.image incl ⊆ X := by
      intro y h
      obtain ⟨x,m,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [inv];exact m⟩
    obtain ⟨x,xm,_⟩ := q.1 e p
    let u := fun i : Fin 3 => b (x,i)
    have small : (univ.image u) ⊆ X := by
      intro y h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by simpa [back,u] using xm⟩
    have uinj : Function.Injective u :=
      fun _ _ h => (Prod.mk.inj (b.injective h)).2
    have low := card_le_card small
    rw [card_image_of_injective _ uinj,card_univ,Fintype.card_fin] at low
    obtain ⟨V,h,l,a⟩ := exists_subsuperset_card_eq sub (card_image_le.trans (r e p)) low
    exact ⟨V,a,h,fun y m => (mem_filter.mp (l m)).2⟩
  choose! U sz sub pr using pad
  let F := G.image U
  have size (e : Finset α) : (e.image incl).card=e.card :=
    card_image_of_injective _ inj
  refine ⟨n,F,T.image incl,⟨?_,?_⟩,size _,?_,?_,?_⟩
  · intro f fm
    obtain ⟨e,p,rfl⟩ := mem_image.mp fm
    obtain ⟨x,xe,xt⟩ := q.1 e p
    exact ⟨incl x,sub e p (mem_image_of_mem _ xe),mem_image_of_mem _ xt⟩
  · intro S a
    have hit : Meets G (S.image back) := by
      intro e m
      obtain ⟨y,ym,ys⟩ := a _ (mem_image_of_mem U m)
      exact ⟨back y,pr e m _ ym,mem_image_of_mem _ ys⟩
    rw [size]
    exact (q.2 _ hit).trans card_image_le
  · intro f p
    obtain ⟨e,u,rfl⟩ := mem_image.mp p
    obtain ⟨B,c,d,h⟩ := tag _ u
    refine ⟨B.image incl,by rw [size]; exact c,disjoint_left.mpr ?_,?_⟩
    · intro y ym yb
      obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
      have a := pr e u _ ym
      rw [inv] at a
      exact disjoint_left.mp d a xm
    intro g a
    obtain ⟨diff,gm⟩ := mem_erase.mp a
    obtain ⟨e',u',rfl⟩ := mem_image.mp gm
    obtain ⟨x,xe,xb⟩ := h e' (mem_erase.mpr ⟨fun v => diff (congrArg U v),u'⟩)
    exact ⟨incl x,sub e' u' (mem_image_of_mem _ xe),mem_image_of_mem _ xb⟩
  · intro f p
    obtain ⟨e,u,rfl⟩ := mem_image.mp p
    exact sz e u
  · have z : (supp G).image incl ⊆ supp F := by
      intro y m
      obtain ⟨x,p,rfl⟩ := mem_image.mp m
      obtain ⟨e,u,w⟩ := mem_biUnion.mp p
      exact in_supp (mem_image_of_mem U u) (sub e u (mem_image_of_mem _ w))
    rw [← size (supp G)]
    refine card_lt_card ⟨z,fun g => ?_⟩
    obtain ⟨e,u,k⟩ := short
    have s : U e ⊆ e.image incl := by
      intro y m
      obtain ⟨x,_,rfl⟩ := mem_image.mp (g (in_supp (mem_image_of_mem U u) m))
      have a := pr e u _ m
      rw [inv] at a
      exact mem_image_of_mem incl a
    have a := card_le_card s
    rw [sz _ u,size] at a
    omega

end Screening.Split.High
