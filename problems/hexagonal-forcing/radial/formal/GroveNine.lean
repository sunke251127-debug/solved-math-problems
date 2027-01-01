import GroveFibers
import GroveSplits

/-! All six choices are real board choices. Their exponents give matching degree-six polynomial bounds within this family. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}
variable {t u v w i' j' a' b' c' d' d : ℕ}

theorem picked_in (r : GoodPick n x y z a b c d) :
    AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z)
      (picked n x y z a b c d) := by
  obtain ⟨v,f,h,g,o,q⟩ := r
  have e := f
  unfold total at e
  exact branched _ _ _ _ _ _ _ _ v (by omega) (by omega) (by omega) (by omega)
    (congrArg degree f) (Shores.Five.area (by omega)).symm

theorem nine_sub (n : ℕ) : nine n ⊆ census n := by
  intro T h
  obtain ⟨⟨x,y,a,b,c,d⟩,p,rfl⟩ := mem_image.mp h
  rw [mem_filter,nice] at p
  exact census_in.mpr ⟨_,picked_in p.2⟩

theorem nine_upper (n : ℕ) : (nine n).card≤n^6 := by
  rw [← box_size]
  exact card_image_le.trans (card_le_card (filter_subset _ _))

theorem picked_parameters (u : GoodPick n x y z a b c d) (v : GoodPick n k i' j' a' b' c' d')
    (e : picked n x y z a b c d=picked n k i' j' a' b' c' d') :
    x=k ∧ y=i' ∧ z=j' := by
  have h := picked_in u
  rw [e] at h
  exact Shores.Five.recovered u.1 v.1 (u.2.1.symm.trans v.2.1) (congrArg cells u.2.1)
    (h.unique (picked_in v))

theorem six_free (m : 35*t≤n) :
    Set.InjOn (fun p => feed n (drawBox n t p)) (box t : Set Six) := by
  rintro ⟨i,j,a,b,c,d⟩ r ⟨u,v,f,g,h,l⟩ s e
  have p := (mem_filter.mp (drawBox_in m r)).2
  have q := (mem_filter.mp (drawBox_in m s)).2
  rw [drawBox,nice] at p q
  change feed n (drawBox n t (i,j,a,b,c,d))=feed n (drawBox n t (u,v,f,g,h,l)) at e
  rw [drawBox,drawBox,feed,feed] at e
  obtain ⟨x,y,_⟩ := picked_parameters p q e
  have j1 : i=u := by unfold firstSize at x;omega
  have j2 : j=v := by unfold nextSize at y;omega
  subst u v
  have w := (wide_parameters m (box_mem.mp r).1 (box_mem.mp r).2.1 rfl rfl rfl).2.2
  have hr := box_mem.mp r
  have hs := box_mem.mp s
  obtain ⟨rfl,v1,v2,v3⟩ := picked_inj w (by unfold apartPick;omega) (by unfold apartPick;omega) e
  rw [Nat.add_left_cancel v1,Nat.add_left_cancel v2,Nat.add_left_cancel v3]

theorem nine_lower (m : 35*t≤n) : t^6≤(nine n).card := by
  let A := (box t).image (fun p => feed n (drawBox n t p))
  have h : A ⊆ nine n := by
    intro T h
    obtain ⟨p,v,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,drawBox_in m v,rfl⟩
  have e := card_le_card h
  rwa [show A.card=t^6 from (card_image_of_injOn (six_free m)).trans (box_size t)] at e

theorem sixth_power (n : ℕ) : (n/35)^6≤(census n).card :=
  (nine_lower (by omega)).trans (card_le_card (nine_sub n))

end Forests
end Hex.Honey
