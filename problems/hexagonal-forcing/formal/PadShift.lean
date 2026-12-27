import TabChecks
import DeepCells

/-! Translate a partial construction and its local interface. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

variable {A : Finset Pt} {j : ℕ} {a : Tab}
def FullAt (C : Cells) (p : Pt) : Prop := C p ∧ ∀ d : I, C (p+dir d)
def Centers (C : Cells) (j : ℕ) : Prop :=
  ∃ S : Finset Pt, S.card=j ∧ ∀ p ∈ S, FullAt C p

theorem Centers.zero (C) : Centers C 0 := ⟨∅,card_empty,by simp⟩

theorem Centers.lower (w : Centers (areaOf A) j) : j ≤ (enclosed A A).card := by
  obtain ⟨S,rfl,h⟩ := w
  exact card_le_card fun p m => in_enclosed.mpr (h p m)

theorem Centers.mono {C T : Cells} (a : Centers C j) (s : ∀ x, C x → T x) :
    Centers T j := by
  obtain ⟨A,rfl,e⟩ := a
  exact ⟨A,rfl,fun p m => ⟨s _ (e _ m).1,fun d => s _ ((e p m).2 d)⟩⟩

theorem Centers.add {C T : Cells} (a : Centers C j) (f : FullAt T u) (e : ¬ C u) :
    Centers (union C T) (j+1) := by
  obtain ⟨A,rfl,g⟩ := a
  refine ⟨insert u A,card_insert_of_notMem (fun m => e (g _ m).1),?_⟩
  intro x m
  rcases mem_insert.mp m with rfl|m
  · exact ⟨Or.inr f.1,fun i => Or.inr (f.2 i)⟩
  exact ⟨Or.inl (g _ m).1,fun i => Or.inl ((g _ m).2 i)⟩

theorem shift_area (A : Finset Pt) (t : Pt) :
    shift t (areaOf A)=areaOf (translated A t) := by
  funext p
  apply propext
  change p-t ∈ A ↔ p ∈ translated A t
  rw [translated,mem_image]
  constructor
  · intro h
    exact ⟨_,h,by rw [add_comm,sub_add_cancel]⟩
  rintro ⟨v,m,rfl⟩
  rwa [add_comm,add_sub_cancel_right]

theorem translated_card (A : Finset Pt) (t : Pt) : (translated A t).card=A.card :=
  card_image_of_injective _ (fun _ _ => add_left_cancel)

theorem Sized.slide (h : Sized P n) (t : Pt) : Sized (relocate t P) n := by
  obtain ⟨A,rfl,u,f⟩ := h
  refine ⟨_,translated_card A t,?_,f.move t⟩
  change shift t P.C=_
  rw [u]
  exact shift_area _ _

theorem Centers.slide {C} (h : Centers C j) (t : Pt) : Centers (shift t C) j := by
  obtain ⟨A,rfl,u⟩ := h
  refine ⟨_,translated_card A t,?_⟩
  intro p m
  obtain ⟨x,a,rfl⟩ := mem_image.mp m
  simp only [FullAt,shift,add_sub_cancel_left,add_assoc]
  exact u x a

def Tab.slide (a : Tab) (t : Pt) : Tab := ⟨t+a.p,t+a.q⟩

theorem Tab.slid (a : Tab) (t : Pt) : (a.slide t).cells=translated a.cells t := by
  simp [Tab.cells,Tab.slide,translated]

theorem Tab.moved (a : Tab) (t : Pt) : (a.slide t).node=move t a.node := by
  simp [Tab.node,Tab.slide,move,B,add_comm]

theorem Port.slide (z : Port P a.cells a.node) (t : Pt) :
    Port (relocate t P) (a.slide t).cells (a.slide t).node := by
  refine ⟨?_,(a.slide t).here,?_⟩
  · intro u m
    rw [a.slid] at m
    have l : areaOf (translated a.cells t) u := m
    rw [← shift_area] at l
    exact z.inside _ l
  intro f g v h
  rw [a.slid,← shift_area] at h
  have e := z.equal ((shift_legal t f).mp g) (shifted_live _ h)
  simpa only [Function.comp_apply,move_back,a.moved] using e

theorem Mobile.slide (h : Mobile P k o c) (t : Pt) :
    Mobile (relocate t P) k (move t o) c := by
  intro f hf S sz
  obtain ⟨g,hg,e,⟨v,hv,d⟩,low,_⟩ := h _ ((shift_legal t _).mp hf) (S.image (move (-t)))
    (card_image_le.trans_lt sz)
  refine ⟨g ∘ move (-t),(shift_legal t _).mpr ?_,?_,⟨move t v,(live_shift _ _).mpr hv,?_⟩,
    ?_,fun _ h => h.elim⟩
  · have eq : (g ∘ move (-t)) ∘ move t = g := by funext w;simp
    rwa [eq]
  · intro w hw a
    have z := e _ (mem_image_of_mem _ hw) (shifted_live t a)
    simpa only [Function.comp_apply,move_back] using z
  · simpa only [Function.comp_apply,move_cancel] using d
  · simpa only [Function.comp_apply,move_cancel] using low

end Hex.Honey
