import FrontChoices
/-! The only lost pins are strict successors of a positive decision
or strict predecessors of a negative decision. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {A X I J K S : Finset β} {x y : β} {b : Bool}

noncomputable def bits (I : Finset β) := fun y => decide (y ∈ I)
@[simp] theorem bit_true : bits I y=true ↔ y ∈ I := by simp [bits]
@[simp] theorem bit_false : bits I y=false ↔ y ∉ I := decide_eq_false_iff_not

def stops (r : β → β → Prop) (A I : Finset β) (y : β) :=
  ∃ u ∈ A, y ≠ u ∧ dir r u (bits I u) y

def lock (r : β → β → Prop) (x : β) (b : Bool) (y : β) := y ≠ x ∧ dir r x b y

theorem dir_law (h : OrderLaw r) (b : Bool) : OrderLaw (dir r · b ·) := by
  cases b
  · exact h.dual
  exact h

theorem on_free (g : Closed r (freed r A x b) J) (m : y ∈ freed r A x b) :
    bits (fill r A x b J) y=bits J y := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_true,bit_true]
  have w := mem_inter (a:=y) (s₁:=fill r A x b J) (s₂:=freed r A x b)
  rw [restrict_fill g,and_iff_left m] at w
  exact w.symm

theorem off_free (g : Closed r (freed r A x b) J) (m : y ∈ A) (v : dir r x b y) :
    bits (fill r A x b J) y=b := by
  have n : y ∉ freed r A x b := fun a => (free_iff.mp a).2 v
  cases b
  · exact bit_false.mpr (fun a => n (g.1 a))
  · exact bit_true.mpr (mem_union_right _ (mem_sdiff.mpr ⟨m,n⟩))

theorem stop_step (h : OrderLaw r) (m : x ∈ A) (g : Closed r (freed r A x b) J) :
    stops r A (fill r A x b J) y ↔ lock r x b y ∨ stops r (freed r A x b) J y := by
  constructor
  · rintro ⟨u,p,n,e⟩
    by_cases z : dir r x b u
    · rw [off_free g p z] at e
      have a := dir_law h b
      exact .inl ⟨fun l => n (l.trans (a.anti z (l ▸ e))),a.trans _ _ _ z e⟩
    have k := free_iff.mpr ⟨p,z⟩
    rw [on_free g k] at e
    exact .inr ⟨_,k,n,e⟩
  rintro (⟨n,e⟩|⟨u,p,n,e⟩)
  · exact ⟨x,m,n,by rw [off_free g m ((dir_law h b).refl _)];exact e⟩
  · exact ⟨u,(free_iff.mp p).1,n,by rw [on_free g p];exact e⟩

noncomputable def openPins (r : β → β → Prop) (A K I : Finset β) :=
  K.filter (fun y => ¬stops r A I y)

noncomputable def available (r : β → β → Prop) (K : Finset β) (x : β) (b : Bool) :=
  K.filter fun y => ¬lock r x b y

theorem open_step (h : OrderLaw r) (m : x ∈ A) (g : Closed r (freed r A x b) J) (K) :
    openPins r A K (fill r A x b J)=
      openPins r (freed r A x b) (available r K x b) J := by
  ext y
  simp only [openPins,available,mem_filter,stop_step h m g]
  tauto

/-- The set K tracks all coordinates which are still eligible to become
pins. We may settle any subset that has no comparisons to A. -/
def Settles (r : β → β → Prop) (A K S : Finset β) (e : ℕ) :=
  S ⊆ K ∧ (K \ S).card=e ∧ ∀ u ∈ A, ∀ v ∈ K \ S, ¬r u v ∧ ¬r v u

theorem settle_count {e} (h : Settles r A K S e) (J : Finset β) :
    (openPins r A K J).card=e+(openPins r A S J).card := by
  have w (v) (m : v ∈ K \ S) : ¬stops r A J v := by
    rintro ⟨u,n,_,a⟩
    obtain ⟨x,y⟩ := h.2.2 _ n _ m
    unfold dir at a
    split at a
    · exact x a
    · exact y a
  have f : openPins r A K J=(K \ S) ∪ openPins r A S J := by
    ext v
    simp only [openPins,mem_filter,mem_union]
    constructor
    · rintro ⟨a,b⟩
      by_cases s : v ∈ S
      · exact .inr ⟨s,b⟩
      exact .inl (mem_sdiff.mpr ⟨a,s⟩)
    rintro (m|⟨s,b⟩)
    · exact ⟨(mem_sdiff.mp m).1,w v m⟩
    · exact ⟨h.1 s,b⟩
  have d : Disjoint (K \ S) (openPins r A S J) := sdiff_disjoint.mono_right (filter_subset _ _)
  rw [f,card_union_of_disjoint d,h.2.1]

end Hex.Frontier
