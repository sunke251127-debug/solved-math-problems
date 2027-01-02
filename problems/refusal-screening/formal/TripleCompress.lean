import TripleSelect

/-! The other private points of the same group consume outside slots.
Remove them, then map each remaining private point into its pair.
This cannot increase the number of slots used outside X. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {A : Fam α} {T X : Finset α}
  {z : Finset α → α} {I : Finset α → Finset α} {K : ℕ}

def mass (A : Fam α) (I : Finset α → Finset α) (i : Finset α) :=
  (A.filter (fun e => I e=i)).card

theorem mass_pos {i : Finset α} (p : i ∈ A.image I) : 1 ≤ mass A I i := by
  obtain ⟨e,m,rfl⟩ := mem_image.mp p
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨m,rfl⟩⟩

theorem mass_sum (A : Fam α) (I : Finset α → Finset α) :
    A.card = ∑ i ∈ A.image I, mass A I i :=
  card_eq_sum_card_fiberwise (f:=I) (fun _ m => mem_image_of_mem I m)

theorem Cut.forced {reserve : ℕ} (c : Cut A z I T X K reserve) {e B : Finset α} (em : e ∈ A)
    (dis : Disjoint e B) (hit : Meets (A.erase e) B) :
    ∃ Z : Finset α, Z ⊆ B \ X ∧ Z.card+1 = mass A I (I e) ∧
      ∀ f ∈ A, I f ≠ I e → Disjoint f Z := by
  let U := A.filter (fun f => I f=I e)
  let D := U.erase e
  have sub : D ⊆ A := (erase_subset _ _).trans (filter_subset _ _)
  have ue : e ∈ U := mem_filter.mpr ⟨em,rfl⟩
  refine ⟨D.image z,?_,?_,?_⟩
  · intro x m
    obtain ⟨f,p,rfl⟩ := mem_image.mp m
    obtain ⟨n,v⟩ := mem_erase.mp p
    obtain ⟨fm,same⟩ := mem_filter.mp v
    obtain ⟨y,yf,yb⟩ := hit f (mem_erase.mpr ⟨n,fm⟩)
    have eq : y=z f := by
      by_contra a
      have yi := c.outer f fm y yf a
      rw [same] at yi
      exact disjoint_left.mp dis (c.inner e em yi) yb
    exact mem_sdiff.mpr ⟨eq ▸ yb,(c.point f fm).2⟩
  · rw [card_image_of_injOn (c.inj.mono (show (D : Set (Finset α)) ⊆ A from sub))]
    exact card_erase_add_one ue
  · intro f fm diff
    refine disjoint_left.mpr fun x xf m => ?_
    obtain ⟨g,p,rfl⟩ := mem_image.mp m
    have q := (mem_filter.mp (mem_erase.mp p).2).2
    have eq := c.unique g (sub p) f fm xf
    exact diff (eq ▸ q)

theorem Cut.replace {reserve : ℕ} (c : Cut A z I T X K reserve) {e B : Finset α} (em : e ∈ A)
    (dis : Disjoint e B) :
    ∃ g : α → α, (∀ x ∈ B, g x ∉ I e) ∧ (∀ x ∈ X, g x=x) ∧
      ∀ f ∈ A, I f ≠ I e → ∀ x ∈ f, g x ∈ I f := by
  classical
  have per (x : α) : ∃ y : α, (x ∈ B → y ∉ I e) ∧ (x ∈ X → y=x) ∧
      ∀ f ∈ A, I f ≠ I e → x ∈ f → y ∈ I f := by
    by_cases m : ∃ f ∈ A, I f ≠ I e ∧ x=z f
    · obtain ⟨f,fm,ne,rfl⟩ := m
      obtain ⟨y,yi,yn⟩ := differ ((c.size f fm).trans (c.size e em).symm) ne
      refine ⟨y,fun _ => yn,fun a => ((c.point f fm).2 a).elim,?_⟩
      intro g gm _ xg
      exact (c.unique f fm g gm xg) ▸ yi
    · refine ⟨x,fun xb xi => disjoint_left.mp dis (c.inner e em xi) xb,fun _ => rfl,?_⟩
      intro f fm n xf
      exact c.outer f fm x xf (fun eq => m ⟨f,fm,n,eq⟩)
  choose g a b d using per
  exact ⟨g,fun x h => a x h,fun x => b x,fun f h n x => d x f h n⟩

theorem Cut.compress {reserve : ℕ} (c : Cut A z I T X K reserve) {i : Finset α} (p : i ∈ A.image I) :
    ∃ C : Finset α, C.card + mass A I i ≤ K ∧
      (C \ X).card + mass A I i + reserve ≤ K ∧ Disjoint i C ∧
      ∀ j ∈ A.image I, j≠i → ∃ u ∈ C, u ∈ j := by
  obtain ⟨e,em,rfl⟩ := mem_image.mp p
  obtain ⟨B,bc,cap,dis,hit⟩ := c.localHit e em
  obtain ⟨Z,sub,sz,avoid⟩ := c.forced em dis hit
  obtain ⟨g,go,stay,good⟩ := c.replace em dis
  let C := (B \ Z).image g
  refine ⟨C,?_,?_,?_,?_⟩
  · have a : C.card ≤ (B \ Z).card := card_image_le
    have b := card_sdiff_add_card_eq_card (show Z ⊆ B from sub.trans sdiff_subset)
    omega
  · have s : C \ X ⊆ ((B \ X) \ Z).image g := by
      intro u m
      obtain ⟨a,b⟩ := mem_sdiff.mp m
      obtain ⟨x,xm,rfl⟩ := mem_image.mp a
      obtain ⟨xb,xn⟩ := mem_sdiff.mp xm
      have nx : x ∉ X := fun h => b ((stay x h).symm ▸ h)
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xb,nx⟩,xn⟩,rfl⟩
    have a := (card_le_card s).trans card_image_le
    have b := card_sdiff_add_card_eq_card sub
    have d := card_sdiff_add_card_inter B X
    omega
  · refine disjoint_left.mpr fun u ui um => ?_
    obtain ⟨x,xm,rfl⟩ := mem_image.mp um
    exact go _ (mem_sdiff.mp xm).1 ui
  · intro j jm ne
    obtain ⟨f,fm,rfl⟩ := mem_image.mp jm
    obtain ⟨x,xf,xb⟩ := hit f (mem_erase.mpr ⟨fun eq => ne (congrArg I eq),fm⟩)
    have n := disjoint_left.mp (avoid f fm ne) xf
    exact ⟨g x,mem_image_of_mem g (mem_sdiff.mpr ⟨xb,n⟩),good f fm ne x xf⟩

end Screening.Hits
