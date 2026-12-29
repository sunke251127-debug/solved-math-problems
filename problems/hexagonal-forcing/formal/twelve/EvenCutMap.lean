import EvenCoreCut

/-! Unmarked recognition with a non-strict half-size bound on all attached sets. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Pendants
variable {K S T U V X Y R : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt} {L : Pt → Finset Pt}

theorem Balanced.mapped {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (e : B=A.image F.f) : S=K.image F.f := by
  rw [← a.recover,← b.recover,e,stem_map]

theorem Balanced.matches {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (e : B=A.image F.f) (i : p ∈ R) : F.f p ∈ T ∧ (L p).image F.f = M (F.f p) := by
  have d := (a.1.leg p i).map F
  rw [← e] at d
  apply b.1.read d
  · rw [a.mapped b e]
    exact mem_image_of_mem _ (a.1.pins i)
  exact b.avoid d (by rw [card_image_of_injective _ F.inj];exact a.2.2.2 p i)

theorem Balanced.frames {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (e : B=A.image F.f) : frame B S=(frame A K).image F.f := by
  rw [a.mapped b e,e,frame_map]

theorem Balanced.pins {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (e : B=A.image F.f) : T=R.image F.f := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun _ i => (a.matches b e i).1)
  intro x j
  have g : A=B.image F.inverse.f := by rw [e,F.unimage]
  exact mem_image.mpr ⟨_,(b.matches a g j).1,F.redo x⟩

theorem Balanced.at_pin {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (e : B=A.image F.f) (i : p ∈ R) :
    v (F.f p)=w p ∧ M (F.f p) ∩ frame B S=(L p ∩ frame A K).image F.f ∧
    M (F.f p) \ frame B S=(L p \ frame A K).image F.f := by
  obtain ⟨j,r⟩ := a.matches b e i
  rw [← b.1.mass _ j,← a.1.mass _ i,← r,card_image_of_injective _ F.inj,a.frames b e,
    image_sdiff _ _ F.inj,image_inter _ _ F.inj]
  exact ⟨rfl,rfl,rfl⟩

theorem Balanced.cardinal {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Balanced H A K R L w) (b : Balanced H B S T M v)
    (g : Congruent A B) : K.card=S.card ∧ (frame A K).card=(frame B S).card ∧ R.card=T.card := by
  obtain ⟨c,F,e⟩ := g
  rw [a.frames b e,a.pins b e,a.mapped b e]
  simp [card_image_of_injective _ F.inj]


def Sizes10 (n : ℕ) := n=7 ∨ n=16 ∨ n=20 ∨ n=24 ∨ n=29 ∨ n=33 ∨ n=37 ∨ n=42

theorem ten_balanced (a : Bundle A K R L w) (s : A.card=84)
    (h : SafeCore Sizes10 K w) (l : ∀ p ∈ R, Sizes10 (L p).card) :
    Balanced Sizes10 A K R L w :=
  ⟨a,h,fun m u => by unfold Sizes10 at u;omega,l⟩

end Pendants

end Hex.Honey
