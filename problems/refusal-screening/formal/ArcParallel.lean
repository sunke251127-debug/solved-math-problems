import ArcCost
import ArcLimit
import Mathlib.Data.Finset.Prod

/-! Taking r+1 labelled copies of every indispensable arc
gives a minimal mixed-failure preserver for every r. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
  {E H J : Finset σ} {X Y : Finset ι} {f g : σ → ι} {e d : σ} {r : ℕ}

variable {β : Type} [DecidableEq β] {F : Finset β}

theorem Needed.parallel (h : Needed H f g) (a : F.card ≤ r+1) :
    MinimalKeep (H ×ˢ F) (H ×ˢ F) (f ∘ Prod.fst) (g ∘ Prod.fst) r := by
  rw [preserver_cost]
  rintro ⟨x,i⟩ m
  have u := (mem_product.mp m).1
  refine ⟨∅,⟨notMem_empty _,notMem_empty _,?_⟩,?_⟩
  · intro w
    apply h x u
    intro S c
    apply w S
    rintro ⟨y,j⟩ n
    obtain ⟨k,_,_,p⟩ := mem_filter.mp n
    have z : y ≠ x := by
      intro eq
      subst y
      exact p (mem_filter.mpr ⟨k,rfl,rfl⟩)
    exact c _ (mem_erase.mpr ⟨z,(mem_product.mp k).1⟩)
  have b : copies (H ×ˢ F) (f ∘ Prod.fst) (g ∘ Prod.fst) (x,i) ⊆ ({x} : Finset σ) ×ˢ F := by
    rintro ⟨y,j⟩ n
    obtain ⟨k,v,z⟩ := mem_filter.mp n
    obtain ⟨k1,k2⟩ := mem_product.mp k
    exact mem_product.mpr ⟨mem_singleton.mpr (h.unique k1 u v z),k2⟩
  simpa using le_trans (card_le_card b) (show (({x} : Finset σ) ×ˢ F).card ≤ r+1 by simpa using a)

def FaultSize (n r m : ℕ) : Prop :=
  ∃ (ι σ : Type) (_ : Fintype ι) (_ : Fintype σ) (_ : DecidableEq ι) (_ : DecidableEq σ)
    (f g : σ → ι), Fintype.card ι = n ∧ Fintype.card σ = m ∧ MinimalKeep univ univ f g r

theorem fault_lower (n r : ℕ) :
    FaultSize n r ((r+1) * max (2*(n-1)) (n^2/4)) := by
  classical
  obtain ⟨ι,σ,i,j,k,f,g,nv,ne,h⟩ := arc_maximum n
  refine ⟨ι,σ × Fin (r+1),i,inferInstance,inferInstance,inferInstance,
    f ∘ Prod.fst,g ∘ Prod.fst,nv,?_,?_⟩
  · rw [Fintype.card_prod,ne,Fintype.card_fin,mul_comm]
  have v := h.parallel (show (univ : Finset (Fin (r+1))).card ≤ r+1 by simp)
  simpa using v

end Screening.Layers
