import FrontMarks
/-! The recurrence is an equality of all coefficients, even for an
arbitrary choice of pivot and any valid settlement of the two branches. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {A X I J K S : Finset β} {x y : β} {b : Bool}

noncomputable def slice (r : β → β → Prop) (A K : Finset β) (j : ℕ) :=
  (choices r A).filter fun I => (openPins r A K I).card=j
noncomputable def spectrum (r : β → β → Prop) (A K : Finset β) (j : ℕ) :=
  (slice r A K j).card
def shift (e : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := if e ≤ j then f (j-e) else 0

theorem slice_iff {j} : I ∈ slice r A K j ↔ Closed r A I ∧ (openPins r A K I).card=j := by
  rw [slice,mem_filter,in_choices]

theorem contribution {e} (h : OrderLaw r) (m : x ∈ A)
    (p : Settles r (freed r A x b) (available r K x b) S e) (j : ℕ) :
    ((slice r A K j).filter fun I => x ∈ I ↔ b=true).card =
      shift e (spectrum r (freed r A x b) S) j := by
  let G := freed r A x b
  have count {J} (g : Closed r G J) :
      (openPins r A K (fill r A x b J)).card=e+(openPins r G S J).card := by
    rw [open_step h m g,settle_count p]
  let P := fun I : Finset β => x ∈ I ↔ b=true
  let T := (slice r A K j).filter P
  have rebuild {I} (u : I ∈ T) :
      Closed r G (I ∩ G) ∧ fill r A x b (I ∩ G)=I ∧ e+(openPins r G S (I ∩ G)).card=j := by
    obtain ⟨a,w⟩ := mem_filter.mp u
    obtain ⟨g,v⟩ := slice_iff.mp a
    have t := restrict_ok g x b
    have eq := fill_restrict g m w
    exact ⟨t,eq,(count t).symm.trans (by rw [eq,v])⟩
  change T.card=_
  unfold shift
  split
  next a =>
    have eq : T=(slice r G S (j-e)).image (fill r A x b) := by
      ext I
      constructor
      · intro u
        obtain ⟨g,f,c⟩ := rebuild u
        exact mem_image.mpr ⟨_,slice_iff.mpr ⟨g,by omega⟩,f⟩
      intro u
      obtain ⟨J,n,rfl⟩ := mem_image.mp u
      obtain ⟨g,v⟩ := slice_iff.mp n
      exact mem_filter.mpr ⟨slice_iff.mpr ⟨fill_ok h g,by rw [count g,v];omega⟩,fill_contains h m g⟩
    rw [eq,spectrum]
    apply card_image_iff.mpr
    intro I a J b w
    have y := restrict_fill (slice_iff.mp a).1
    have z := restrict_fill (slice_iff.mp b).1
    exact y.symm.trans ((congrArg (· ∩ G) w).trans z)
  next a =>
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨I,n⟩
    have := (rebuild n).2.2
    omega

theorem recurrence {e f} (h : OrderLaw r) (m : x ∈ A)
    (p : Settles r (freed r A x true) (available r K x true) S e)
    (q : Settles r (freed r A x false) (available r K x false) X f) (j : ℕ) :
    spectrum r A K j = shift e (spectrum r (freed r A x true) S) j +
      shift f (spectrum r (freed r A x false) X) j := by
  rw [← contribution h m p,← contribution h m q]
  simp only [iff_true,Bool.false_eq_true,iff_false]
  exact (card_filter_add_card_filter_not (s:=slice r A K j) (fun I => x ∈ I)).symm

theorem finish (r : β → β → Prop) (j : ℕ) :
    spectrum r ∅ ∅ j=if j=0 then 1 else 0 := by
  have e : choices r ∅={∅} := by
    ext I
    simp [in_choices,Closed]
  by_cases b : j=0 <;> simp [spectrum,slice,e,openPins,eq_comm,b]

end Hex.Frontier
