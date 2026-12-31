import TrioPrice

/-! Attach a neutral leaf to a fragment while preserving an active outer terminal. One further pin is necessary if that terminal can be silenced and is not yet silent. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Lark
open Grow
variable {P Q : Patch} {U V₀ : Finset V} {k l : ℕ} {b : Bool} {S T X A B R : Finset Pt}

/-- A query inside the terminal supplies no information when its values are already fixed.
If it is never queried, a nonsilent terminal can instead be silenced. -/
theorem credit (z : Permits P V₀ b) (v : U ⊆ V₀) (j : ∀ p ∈ V₀, Live P.C p)
    (a : FixedCost P V₀ k) :
    ∀ f, Legal P f → FreeAt P U b (k+toll U b f) f := by
  intro f h D d
  by_cases e : (D \ V₀).card<k
  · obtain ⟨g,m,w,x,t⟩ := a _ h _ e
    refine ⟨g,m,?_,x,.inl fun p i => t p (v i)⟩
    intro p i l
    by_cases b : p ∈ V₀
    · exact t p b
    exact w _ (mem_sdiff.mpr ⟨i,b⟩) l
  have c := card_le_card (show D \ V₀ ⊆ D from sdiff_subset)
  have r : ¬∀ p ∈ U, f p=b := by
    intro m
    rw [toll,if_pos m] at d
    omega
  rw [toll,if_neg r] at d
  have eq := eq_of_subset_of_card_le (show D \ V₀ ⊆ D from sdiff_subset) (by omega)
  push Not at r
  obtain ⟨p,i,q⟩ := r
  let g := fun x => if x ∈ V₀ then b else f x
  refine ⟨g,z _ h _ (fun _ _ n => if_neg n) (fun _ m => if_pos m),?_,
    ⟨p,j p (v i),?_⟩,.inr fun u l => if_pos (v l)⟩
  · intro y u _
    exact if_neg (mem_sdiff.mp (show y ∈ D \ V₀ from eq.symm ▸ u)).2
  simpa only [g,if_pos (v i)] using q.symm

structure Coupler (A R T : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  flat : Flat A
  plug : Flat T
  ext : R ⊆ A
  sub : T ⊆ A
  sep : Apart T R
  proof : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧ Held P (verts T) ∧
    UniformOn P (verts R) ∧ Permits P (verts R) true ∧ Permits P (verts T) b ∧
    FixedCost P (verts T ∪ verts R) k

theorem Coupler.extend (z : Coupler A R T b k) (x : Limb T X b l)
    (e : Apart (A \ T) X) (l₀ : S ⊆ R) (r : Disjoint S B)
    (eq : S ∪ B=A ∪ X) : BranchCredit S B true (k+l) := by
  obtain ⟨P,p,m,h,u,o,g,c⟩ := z.proof
  obtain ⟨Q,q,n,v,w⟩ := x.witness
  have t := CommonDisk.meet z.plug z.sub e
  have a := t.overlap_at p q m n h v
  have l₁ : ∀ y ∈ verts R, Live P.C y := by
    intro y i
    rw [p,← live_repr]
    exact verts_mono z.ext i
  have b := a.add g c w l₁ z.sep.vertices
  have s := a.permit_next o l₁ z.sep.vertices
  have f := t.join z.flat x.flat
  have y := overlay_cells (U:=verts T) p q
  have g' : A ∪ (T ∪ X)=S ∪ B := by rw [← union_assoc,union_eq_left.mpr z.sub,eq]
  rw [g'] at f y
  refine ⟨f,r,_,y,a.perfect,?_,credit s (verts_mono l₀) (fun _ i =>
    live_union.mpr (.inl (l₁ _ i))) b⟩
  exact fun F m x i y j => u F (a.legal.mp m).1 x (verts_mono l₀ i) y (verts_mono l₀ j)

end Lark
end Hex.Honey
