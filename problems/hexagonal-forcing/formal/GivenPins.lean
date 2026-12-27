import Observations
import LinkOrder

/-! Conditional pinning on a physical patch costs one per mandatory
coordinate outside the image of the given vertices. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {h n m d : ℕ} {T : QuotientData h n m d} {R : Matrix m}
   {hop : Fin m → Fin m → Fin d} {f : Fin m → Bool} {K S : Finset V}

theorem quotient_test (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (v : Active T.patch K) (u : Active T.patch S) (g : OrderStates R.rel f) :
    Test T.patch (f ∘ T.block) K S ↔ pins R.rel f ⊆ K.image T.block ∪ S.image T.block := by
  rw [← (R.law e).pin_iff g]
  constructor
  · intro t w l y
    have r := t.2 _ (T.write a ((T.links.same_states R hop b _).mpr l))
      (fun _ k => (y _ (mem_union_left _ (mem_image_of_mem T.block k))).symm)
      (fun _ k => (y _ (mem_union_right _ (mem_image_of_mem T.block k))).symm)
    funext i
    obtain ⟨p,q⟩ := T.rep a i
    simpa only [Function.comp_apply,q] using r _ p
  intro z
  refine ⟨u,?_⟩
  intro w l y j
  obtain ⟨x,t,m⟩ := T.read a w l
  have r := z x ((T.links.same_states R hop b _).mp t) (by
    intro i h
    rcases mem_union.mp h with h|h
    · obtain ⟨p,k,rfl⟩ := mem_image.mp h
      exact (y _ k).symm.trans (m _ (v _ k))
    obtain ⟨p,k,rfl⟩ := mem_image.mp h
    exact (j _ k).symm.trans (m _ (u _ k)))
  subst x
  exact m

theorem quotient_price (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (v : Active T.patch K) (g : OrderStates R.rel f) :
    Fee T.patch (f ∘ T.block) K (pins R.rel f \ K.image T.block).card := by
  let S := pins R.rel f \ K.image T.block
  constructor
  · have u : Active T.patch (S.image T.representative) := by
      intro v m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact (T.rep a _).1
    refine ⟨_,(quotient_test a b e v u g).mpr ?_,card_image_le⟩
    intro i m
    by_cases h : i ∈ K.image T.block
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem T.representative
      (show i ∈ S from mem_sdiff.mpr ⟨m,h⟩),(T.rep a i).2⟩)
  intro U h
  have t := (quotient_test a b e v h.1 g).mp h
  have q : S ⊆ U.image T.block := by
    intro i p
    obtain ⟨x,y⟩ := mem_sdiff.mp p
    exact (mem_union.mp (t x)).resolve_left y
  exact (card_le_card q).trans card_image_le

end Hex.Honey.Charge
