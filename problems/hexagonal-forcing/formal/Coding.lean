import Spectrum
import FrontRecur
import FrontRoot

/-! A reusable bridge from an order encoding to individual maximum
independent sets, their pin prices and the full distribution. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
structure Coding (A : Finset Pt) (β : Type) (r : β → β → Prop) where
  label : V → β
  law : OrderLaw r
  both : ∀ b t, ∃ v ∈ verts A, label v=b ∧ v.1=t
  read : ∀ X, Maximum (· ∈ A) X → ∃ f, OrderStates r f ∧
    ∀ v ∈ verts A, v ∈ X ↔ f (label v)=v.1
  write : ∀ f, OrderStates r f → ∃ X, Maximum (· ∈ A) X ∧
    ∀ v ∈ verts A, v ∈ X ↔ f (label v)=v.1

noncomputable def World.coding (D : World) : Coding D.A D.Block D.le where
  label := D.lab
  law := D.law
  both := D.mark
  read _ a := ⟨_,D.max_read a⟩
  write _ := D.max_write

namespace Coding
variable {A : Finset Pt} {β : Type} {r : β → β → Prop} (C : Coding A β r)
  {X S : Finset V} {f g : β → Bool}

noncomputable def send (f : β → Bool) := (verts A).filter fun v => f (C.label v)=v.1

theorem in_send {v} : v ∈ C.send f ↔ v ∈ verts A ∧ f (C.label v)=v.1 := mem_filter

theorem encode (h : Maximum (· ∈ A) X) (e : ∀ v ∈ verts A, v ∈ X ↔ f (C.label v)=v.1) :
    C.send f=X := by
  ext v
  rw [C.in_send]
  exact ⟨fun ⟨m,a⟩ => (e v m).mpr a,fun n => by
    have b := (independent_touch.mp h.1).1 n
    exact ⟨b,(e v b).mp n⟩⟩

theorem decode (h : Maximum (· ∈ A) X) :
    ∃ f, OrderStates r f ∧ C.send f=X := by
  obtain ⟨f,b,e⟩ := C.read _ h
  exact ⟨f,b,C.encode h e⟩

theorem max_of (g : OrderStates r f) : Maximum (· ∈ A) (C.send f) := by
  obtain ⟨X,h,a⟩ := C.write f g
  rw [C.encode h a]
  exact h

theorem inject : Function.Injective C.send := by
  intro f g h
  funext b
  obtain ⟨v,a,c,t⟩ := C.both b (f b)
  have y : v ∈ C.send g := h ▸ C.in_send.mpr ⟨a,by rw [c,t]⟩
  have := (C.in_send.mp y).2
  rwa [c,t,eq_comm] at this

theorem compel_iff (s : S ⊆ C.send f) :
    Chart.compels A (C.send f) S ↔ Identifies (OrderStates r) f (S.image C.label) := by
  constructor
  · intro m g n a
    apply C.inject
    apply m.2 _ (C.max_of n)
    intro v t
    obtain ⟨u,b⟩ := C.in_send.mp (s t)
    exact C.in_send.mpr ⟨u,(a _ (mem_image_of_mem _ t)).symm.trans b⟩
  intro b
  refine ⟨s,fun Y n p => ?_⟩
  obtain ⟨g,h,rfl⟩ := C.decode n
  apply congrArg C.send
  apply b _ h
  intro x a
  obtain ⟨v,t,rfl⟩ := mem_image.mp a
  exact (C.in_send.mp (s t)).2.trans (C.in_send.mp (p t)).2.symm

variable [Fintype β]
theorem price (h : OrderStates r f) : PinPrice A (C.send f) (pins r f).card := by
  choose v ev using fun b => C.both b (f b)
  have e (b) := (ev b).2.1
  have inj : Function.Injective v := fun b a z => (e b).symm.trans ((congrArg _ z).trans (e a))
  have s : (pins r f).image v ⊆ C.send f := by
    intro p m
    obtain ⟨b,_,rfl⟩ := mem_image.mp m
    exact C.in_send.mpr ⟨(ev b).1,by rw [e,(ev b).2.2]⟩
  refine ⟨⟨_,(C.compel_iff s).mpr ((C.law.pin_iff h _).mpr ?_),
    card_image_of_injective _ inj⟩,fun S g => ?_⟩
  · intro b a
    exact mem_image.mpr ⟨_,mem_image_of_mem _ a,e b⟩
  exact (card_le_card ((C.law.pin_iff h _).mp ((C.compel_iff g.1).mp g))).trans card_image_le

theorem price_iff (h : OrderStates r f) (j : ℕ) :
    PinPrice A (C.send f) j ↔ (pins r f).card=j := by
  have p := C.price h
  refine ⟨fun g => ?_,fun e => e ▸ p⟩
  obtain ⟨X,u,rfl⟩ := g.1
  obtain ⟨S,a,b⟩ := p.1
  exact le_antisymm (p.2 _ u) ((g.2 _ a).trans b.le)

include C in
theorem distribution (j : ℕ) : frequency A j=spectrum r univ univ j := by
  let L := fun I => C.send (bits I)
  have e : bin A j=(slice r univ univ j).image L := by
    ext X
    constructor
    · intro m
      obtain ⟨a,b⟩ := in_bin.mp m
      obtain ⟨f,h,rfl⟩ := C.decode a
      let I := univ.filter fun x => f x=true
      have g : bits I=f := funext fun x => Bool.eq_iff_iff.mpr (by simp [I])
      have z : Closed r univ I := closed_top.mpr (g.symm ▸ h)
      exact mem_image.mpr ⟨I,slice_iff.mpr ⟨z,by rw [open_root z,g];exact (C.price_iff h _).mp b⟩,
        congrArg C.send g⟩
    intro m
    obtain ⟨I,v,rfl⟩ := mem_image.mp m
    obtain ⟨h,t⟩ := slice_iff.mp v
    rw [open_root h] at t
    exact in_bin.mpr ⟨C.max_of (closed_top.mp h),(C.price_iff (closed_top.mp h) j).mpr t⟩
  have inj : Function.Injective L := by
    intro I J y
    ext u
    rw [← bit_true,← bit_true,C.inject y]
  rw [frequency,e,card_image_of_injective _ inj]
  rfl

end Coding
end Hex.Honey
