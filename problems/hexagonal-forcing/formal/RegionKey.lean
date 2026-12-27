import ClipBridge
import Coding

/-! Changing coordinates on a clipped region. A chart which interchanges
black and white complements every bit, including the terminal polarity. -/
namespace Hex
open Finset
open scoped Classical

theorem state_detect {β : Type} {r : β → β → Prop} (l : OrderLaw r) {x y : β}
    (t : ∀ f, OrderStates r f → f x=true → f y=true) : r x y := by
  let f := fun z => decide (r x z)
  have g : OrderStates r f := fun u v h a =>
    decide_eq_true (l.trans x u v (of_decide_eq_true a) h)
  exact of_decide_eq_true (t f g (decide_eq_true (l.refl x)))

theorem state_separates {β : Type} {r : β → β → Prop} (l : OrderLaw r) {x y : β}
    (t : ∀ f, OrderStates r f → f x=f y) : x=y :=
  l.anti (state_detect l fun f a h => (t f a).symm.trans h)
    (state_detect l fun f a h => (t f a).trans h)

namespace Honey
def recolour (c b : Bool) := if b then !c else c
@[simp] theorem recolour_twice (c b) : recolour c (recolour c b)=b := by cases c <;> cases b <;> rfl

@[simp] theorem recolour_same {c a b} : recolour c a=recolour c b ↔ a=b :=
  ⟨fun h => by simpa only [recolour_twice] using congrArg (recolour c) h,congrArg _⟩

variable {A : Finset Pt} {β : Type} {r : β → β → Prop} {c : Bool} {X : Finset V}

theorem Coding.truth_send (C : Coding A β r) (f : β → Bool) {v} (h : v ∈ verts A) :
    truth (C.send f) v=f (C.label v) := by
  have g := C.in_send (v:=v) (f:=f)
  rw [← truth_mem,and_iff_right h] at g
  exact (show ∀ a b c : Bool, (a=c ↔ b=c) → a=b by decide) _ _ _ g

namespace World
variable (D : World) {i : D.Area}

structure Key (i : D.Area) (r : β → β → Prop) (c : Bool) where
  slot : D.Block → β
  law : OrderLaw r
  onto : ∀ b, ∃ x ∈ D.sites i, slot x=b
  inj : ∀ x ∈ D.sites i, ∀ y ∈ D.sites i, slot x=slot y → x=y
  fromLocal : ∀ f, OrderStates r f → ∃ s, OrderStates D.le s ∧
    ∀ x ∈ D.sites i, s x=recolour c (f (slot x))
  toLocal : ∀ s, OrderStates D.le s → ∃ f, OrderStates r f ∧
    ∀ x ∈ D.sites i, s x=recolour c (f (slot x))

theorem placed_key (h : (D.sector i).Compact) (C : Coding A β r)
    (F : Chart c) (y : A.image F.f=D.clip i) : ∃ K : D.Key i r c,
      ∀ w ∈ verts A, K.slot (D.lab (F.point w))=C.label w := by
  choose! v m e using fun b (a : b ∈ D.sites i) => D.atSite.mp a
  let hit := fun u => C.label (F.inverse.point u)
  let slot := hit ∘ v
  have u (b) (a : b ∈ D.sites i) : v b ∈ verts (D.clip i) :=
    verts_mono subset_union_left (m _ a)
  have read (f) (g : OrderStates r f) :
      ∃ s, OrderStates D.le s ∧ ∀ w ∈ verts (D.clip i), s (D.lab w)=recolour c (f (hit w)) := by
    have t := F.maximum (C.max_of g)
    rw [y] at t
    obtain ⟨s,z,l⟩ := D.read_clip h t
    refine ⟨s,z,fun w a => ?_⟩
    rw [← l w a]
    rw [← y,← F.verts_image] at a
    obtain ⟨w,b,rfl⟩ := mem_image.mp a
    rw [F.truth_map,C.truth_send _ b]
    simp only [hit,F.unpoint,recolour]
  have forward (f) (g : OrderStates r f) :
      ∃ s, OrderStates D.le s ∧ ∀ x ∈ D.sites i, s x=recolour c (f (slot x)) := by
    obtain ⟨s,a,t⟩ := read f g
    exact ⟨s,a,fun x n => (congrArg s (e x n)).symm.trans (t _ (u x n))⟩
  have back (s) (x : OrderStates D.le s) :
      ∃ f, OrderStates r f ∧ ∀ b ∈ D.sites i, s b=recolour c (f (slot b)) := by
    obtain ⟨X,l,w⟩ := D.write_clip h x
    rw [← y] at l
    have t := F.inverse.maximum l
    rw [F.unimage] at t
    obtain ⟨f,a,d⟩ := C.decode t
    refine ⟨_,a,fun b n => ?_⟩
    have p : F.inverse.point (v b) ∈ verts A := by
      have j := u b n
      rw [← y] at j
      have k := mem_image_of_mem F.inverse.point j
      rwa [F.inverse.verts_image,F.unimage] at k
    have q := C.truth_send f p
    rw [d,F.inverse.truth_map,w _ (u b n),e b n] at q
    change recolour c (s b)=f (slot b) at q
    exact (recolour_twice c _).symm.trans (congrArg _ q)
  have locate (w) (a : w ∈ verts A) : slot (D.lab (F.point w))=C.label w := by
    have b : F.point w ∈ verts (D.clip i) := by rw [← y,← F.verts_image];exact mem_image_of_mem _ a
    have l := D.clip_label b
    refine state_separates C.law (fun f g => (recolour_same (c:=c)).mp ?_)
    obtain ⟨s,_,d⟩ := read f g
    have g := d _ b
    simp only [hit,F.unpoint] at g
    exact (d _ (u _ l)).symm.trans ((congrArg s (e _ l)).trans g)
  refine ⟨⟨slot,C.law,?_,?_,forward,back⟩,locate⟩
  · intro x
    obtain ⟨w,a,j,_⟩ := C.both x true
    have b : F.point w ∈ verts (D.clip i) := by rw [← y,← F.verts_image];exact mem_image_of_mem _ a
    exact ⟨_,D.clip_label b,(locate w a).trans j⟩
  intro x a z b l
  apply state_separates D.law
  intro s g
  obtain ⟨f,_,d⟩ := back s g
  rw [d _ a,d _ b,l]

theorem region_key (h : (D.sector i).Compact) (C : Coding A β r)
    (F : Chart c) (y : A.image F.f=D.clip i) : Nonempty (D.Key i r c) := by
  obtain ⟨K,_⟩ := D.placed_key h C F y
  exact ⟨K⟩

end World
end Honey
end Hex
