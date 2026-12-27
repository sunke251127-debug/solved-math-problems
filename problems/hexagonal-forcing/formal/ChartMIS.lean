import Partners

/-! Transport of maximum independent sets and optimality. -/
namespace Hex.Honey
open Finset

theorem independent_touch {X : Finset V} {A : Finset Pt} :
    Independent (· ∈ A) X ↔ X ⊆ verts A ∧ ∀ u ∈ X, ∀ v ∈ X, ¬Touch A u v := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨fun _ m => (live_repr ..).mpr (h _ m),fun u m v n h => ?_⟩
    obtain ⟨p,q,e,r⟩ := touch_edge_iff.mp h
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g p q e m n
    · exact g p q e n m
  rintro ⟨h,g⟩
  exact ⟨fun _ m => (live_repr ..).mp (h m),fun p q e m n =>
    g _ m _ n (touch_edge_iff.mpr ⟨p,q,e,.inl ⟨rfl,rfl⟩⟩)⟩

namespace Chart
variable {c : Bool} (F : Chart c) {A : Finset Pt} {X S Y : Finset V} {k : ℕ}

theorem independent (h : Independent (· ∈ A) X) :
    Independent (· ∈ A.image F.f) (X.image F.point) := by
  obtain ⟨s,t⟩ := independent_touch.mp h
  refine independent_touch.mpr ⟨by rw [← F.verts_image];exact image_mono _ s,?_⟩
  intro u m v n a
  obtain ⟨p,g,rfl⟩ := mem_image.mp m
  obtain ⟨q,b,rfl⟩ := mem_image.mp n
  exact t p g q b (F.reflect_touch a)

theorem maximum (h : Maximum (· ∈ A) X) :
    Maximum (· ∈ A.image F.f) (X.image F.point) := by
  refine ⟨F.independent h.1,fun Y m => ?_⟩
  have y := F.inverse.independent m
  rw [F.unimage] at y
  have g := h.2 _ y
  rw [card_image_of_injective _ F.inverse.point_inj] at g
  rw [card_image_of_injective _ F.point_inj]
  exact g

def compels (A : Finset Pt) (X S : Finset V) : Prop :=
  S ⊆ X ∧ ∀ Y, Maximum (· ∈ A) Y → S ⊆ Y → Y=X

theorem compel (h : compels A X S) :
    compels (A.image F.f) (X.image F.point) (S.image F.point) := by
  refine ⟨image_mono _ h.1,fun Y a b => ?_⟩
  have x := F.inverse.maximum a
  rw [F.unimage] at x
  have m : S ⊆ Y.image F.inverse.point :=
    fun v h => mem_image.mpr ⟨_,b (mem_image_of_mem _ h),F.unpoint _⟩
  have e := h.2 _ x m
  rw [← e,image_image]
  simp [Function.comp_def,F.repoint]

theorem witness (h : Witness (· ∈ A) k) : Witness (· ∈ A.image F.f) k := by
  obtain ⟨X,S,a,b,m,n⟩ := h
  have t := F.compel (A:=A) (X:=X) (S:=S) ⟨b,n⟩
  exact ⟨_,_,F.maximum a,t.1,card_image_le.trans m,t.2⟩

theorem forcing_image (A : Finset Pt) : forcing (A.image F.f)=forcing A := by
  apply le_antisymm
  · exact (witness_iff ..).mp (F.witness ((witness_iff ..).mpr le_rfl))
  have h := F.inverse.witness ((witness_iff (A.image F.f) _).mpr le_rfl)
  rw [F.unimage] at h
  exact (witness_iff ..).mp h
end Chart

def Optimal (A : Finset Pt) (k : ℕ) :=
  Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧ A.card=H k

namespace Congruent
variable {A B : Finset Pt} {k : ℕ}

theorem convey (a : Congruent A B) (h : Optimal A k) : Optimal B k := by
  obtain ⟨c,F,rfl⟩ := a
  exact ⟨F.hex h.1,F.perfect h.2.1,(F.forcing_image _).trans h.2.2.1,
    (card_image_of_injective _ F.inj).trans h.2.2.2⟩

theorem preserves (a : Congruent A B) : Optimal A k ↔ Optimal B k :=
  ⟨a.convey,a.symm.convey⟩
end Congruent
end Hex.Honey
