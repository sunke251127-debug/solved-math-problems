import CutRecover

/-! Area, sockets and the original uncut centre are determined by an unmarked assembly. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}
variable {R : Finset Pt} {L : Pt → Finset Pt}

def frame (A K : Finset Pt) := K ∪ (A.filter fun x => ∃ y ∈ K, Adj y x)

theorem frame_map (F : Chart c) (A K : Finset Pt) :
    frame (A.image F.f) (K.image F.f)=(frame A K).image F.f := by
  unfold frame
  rw [image_union]
  congr 1
  ext z
  constructor
  · intro m
    obtain ⟨i,y,j,d⟩ := mem_filter.mp m
    obtain ⟨x,u,rfl⟩ := mem_image.mp i
    obtain ⟨p,v,rfl⟩ := mem_image.mp j
    exact mem_image_of_mem _ (mem_filter.mpr ⟨u,p,v,chart_back F d⟩)
  intro i
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  obtain ⟨v,p,j,d⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨mem_image_of_mem _ v,_,mem_image_of_mem _ j,F.adj d⟩

theorem Ready.frames {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Ready H A K R L w) (b : Ready H B S T M v)
    (e : B=A.image F.f) : frame B S=(frame A K).image F.f := by
  rw [a.rigid.rigid b.rigid e,e,frame_map]

theorem Ready.pins {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Ready H A K R L w) (b : Ready H B S T M v)
    (e : B=A.image F.f) : T=R.image F.f := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ i => (a.matches b e i).1)
  intro x j
  have g : A=B.image F.inverse.f := by rw [e,F.unimage]
  exact mem_image.mpr ⟨_,(b.matches a g j).1,F.redo x⟩

theorem Ready.at_pin {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Ready H A K R L w) (b : Ready H B S T M v)
    (e : B=A.image F.f) (i : p ∈ R) :
    v (F.f p)=w p ∧ M (F.f p) ∩ frame B S=(L p ∩ frame A K).image F.f ∧
    M (F.f p) \ frame B S=(L p \ frame A K).image F.f := by
  obtain ⟨j,r⟩ := a.matches b e i
  rw [← b.1.mass _ j,← a.1.mass _ i,← r,card_image_of_injective _ F.inj,a.frames b e,
    image_sdiff _ _ F.inj,image_inter _ _ F.inj]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.cardinal {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Ready H A K R L w) (b : Ready H B S T M v)
    (g : Congruent A B) : K.card=S.card ∧ (frame A K).card=(frame B S).card ∧ R.card=T.card := by
  obtain ⟨c,F,e⟩ := g
  rw [a.frames b e,a.pins b e,a.rigid.rigid b.rigid e]
  simp [card_image_of_injective _ F.inj]

end Pendants
end Hex.Honey
