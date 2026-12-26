import Pins
namespace Hex.Honey
open Finset

variable {P : Patch} {C : Cells} {k : ℕ} {o : Pt}

@[simp] theorem move_cancel (t : Pt) (v : V) : move (-t) (move t v) = v := by
  cases v; simp [move]

@[simp] theorem move_back (t : Pt) (v : V) : move t (move (-t) v) = v := by
  cases v; simp [move]

theorem moved_edge (t : Pt) (p q : Pt) :
    Edge (shift t C) p q ↔ Edge C (p-t) (q-t) := by
  constructor
  · rintro ⟨a,h,d,rfl,rfl⟩
    exact ⟨a-t,h,d,by rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm],by rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]⟩
  · rintro ⟨a,h,d,r,s⟩
    refine ⟨a+t,by simpa [shift] using h,d,?_,?_⟩
    · rw [sub_eq_iff_eq_add.mp r,add_right_comm]
    · rw [sub_eq_iff_eq_add.mp s,add_right_comm]

theorem live_shift (t : Pt) (v : V) :
    Live (shift t C) (move t v) ↔ Live C v := by
  constructor
  · rintro ⟨p,q,h,u⟩
    refine ⟨p-t,q-t,(moved_edge _ _ _).mp h,?_⟩
    rcases u with h|h
    · left
      have e := congrArg (move (-t)) h
      rw [move_cancel] at e
      simpa only [move,B,sub_eq_add_neg] using e
    · right
      have e := congrArg (move (-t)) h
      rw [move_cancel] at e
      simpa only [move,W,sub_eq_add_neg] using e
  · rintro ⟨p,q,h,u⟩
    refine ⟨p+t,q+t,(moved_edge _ _ _).mpr (by simpa using h),?_⟩
    rcases u with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem shifted_live (t : Pt) {v : V} (h : Live (shift t C) v) :
    Live C (move (-t) v) :=
  (live_shift t _).mp (by rwa [move_back])

theorem shift_perfect (t : Pt) (h : Perfect P) : Perfect (relocate t P) := by
  constructor
  · intro p q a
    exact (moved_edge t p q).mpr (h.adjacent _ _ a)
  · intro p q a
    obtain ⟨⟨u,l⟩,⟨v,r⟩⟩ := h.cover _ _ ((moved_edge _ _ _).mp a)
    exact ⟨⟨u+t,by simpa [relocate] using l⟩,⟨v+t,by simpa [relocate] using r⟩⟩
  · intro p q q' u v
    exact sub_left_inj.mp (h.left (p-t) (q-t) (q'-t) u v)
  · intro p p' q u v
    exact sub_left_inj.mp (h.right (p-t) (p'-t) (q-t) u v)

theorem shift_legal (t : Pt) (f : State) :
    Legal (relocate t P) f ↔ Legal P (f ∘ move t) := by
  constructor
  · intro h
    exact ⟨fun p q a => h.1 (p+t) (q+t) ((moved_edge _ _ _).mpr (by simpa using a)),
      fun p q a => h.2 (p+t) (q+t) (by simpa [relocate] using a)⟩
  · intro h
    constructor
    · intro p q e
      have := h.1 _ _ ((moved_edge t p q).mp e)
      simpa [Function.comp,move,B,W] using this
    · intro p q e
      have := h.2 (p-t) (q-t) e
      simpa [Function.comp,move,B,W] using this

theorem shift_enough (t : Pt) (h : Enough P k (fun _ => True)) :
    Enough (relocate t P) k (fun _ => True) := by
  obtain ⟨S,sz,inside,force⟩ := h
  refine ⟨S.image (move t),card_image_le.trans sz,?_,?_⟩
  · intro v hv
    obtain ⟨a,r,rfl⟩ := mem_image.mp hv
    exact (live_shift _ _).mpr (inside a r)
  · intro f hf _ pins v hv
    have g := force (f ∘ move t) ((shift_legal _ _).mp hf) trivial
      (fun a ha => pins _ (mem_image_of_mem _ ha)) _ (shifted_live t hv)
    simpa only [Function.comp_apply,move_back] using g

theorem shift_required (t : Pt) (h : Required P k o (fun _ => False)) :
    Required (relocate t P) k (o+t) (fun _ => False) := by
  intro f hf S sz
  obtain ⟨g,hg,e,⟨v,hv,n⟩,low,_⟩ := h _ ((shift_legal t _).mp hf) (S.image (move (-t)))
    (card_image_le.trans_lt sz)
  refine ⟨g ∘ move (-t),(shift_legal t _).mpr ?_,?_,⟨move t v,(live_shift _ _).mpr hv,?_⟩,
    ?_,fun _ h => h.elim⟩
  · have eq : (g ∘ move (-t)) ∘ move t = g := by funext w;simp
    rwa [eq]
  · intro w hw a
    have z := e _ (mem_image_of_mem _ hw) (shifted_live t a)
    simpa only [Function.comp_apply,move_back] using z
  · simpa only [Function.comp_apply,move_cancel] using n
  · change g (move (-t) (move t (B o)))=true → f (move t (B o))=true
    rw [move_cancel]
    exact low
end Hex.Honey
