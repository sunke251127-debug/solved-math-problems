import Observations
import Slide

/-! A finite indexing of legal labelings modulo equality on the
physical patch. Both pairing and translation preserve bijectivity. -/
namespace Hex.Honey.Charge
open Finset
open scoped Classical

structure Listing (P : Patch) {α : Type} (S : Finset α) (paint : α → State) : Prop where
  legal : ∀ i ∈ S, Legal P (paint i)
  onto : ∀ f, Legal P f → ∃ i ∈ S, Same P f (paint i)
  one : ∀ i ∈ S, ∀ j ∈ S, Same P (paint i) (paint j) → i=j

variable {P Q : Patch} {α β : Type} {S : Finset α} {T : Finset β}
  {f : α → State} {g : β → State} {i : Pt}

noncomputable def splice (P : Patch) (u v : State) : State :=
  fun x => if Live P.C x then u x else v x

theorem splice_left (P : Patch) (u v : State) : Same P (splice P u v) u :=
  fun _ e => if_pos e

theorem splice_right (z : Seam P Q i) {u v : State} (a : Legal P u) (b : Legal Q v)
    (e : u (B i)=v (B i)) : Same Q (splice P u v) v := by
  intro x h
  by_cases p : Live P.C x
  · rw [splice_left P _ _ _ p]
    rcases crossing z.sp z.sq p h with rfl|rfl
    · exact e
    rw [← a.2 _ _ z.mp,← b.2 _ _ z.mq,e]
  exact if_neg p

noncomputable def joined (P : Patch) (f : α → State) (g : β → State) (x : α × β) : State :=
  splice P (f x.1) (g x.2)

theorem Listing.join (l : Listing P S f) (r : Listing Q T g)
    (p : Perfect P) (q : Perfect Q) (z : Seam P Q i)
    {W : Finset (α × β)} (w : ∀ x y, (x,y) ∈ W ↔
      x ∈ S ∧ y ∈ T ∧ f x (B i)=g y (B i)) :
    Listing (paste P Q) W (joined P f g) := by
  constructor
  · rintro ⟨x,y⟩ m
    obtain ⟨a,b,e⟩ := (w x y).mp m
    have u := l.legal x a
    have v := r.legal y b
    exact legal_paste.mpr ⟨u.eqOn p (splice_left _ _ _),v.eqOn q (splice_right z u v e)⟩
  · intro h d
    obtain ⟨u,v⟩ := legal_paste.mp d
    obtain ⟨x,a,j⟩ := l.onto h u
    obtain ⟨y,b,k⟩ := r.onto h v
    have e := (j _ (black (p.adjacent _ _ z.mp))).symm.trans (k _ (black (q.adjacent _ _ z.mq)))
    exact ⟨(x,y),(w ..).mpr ⟨a,b,e⟩,(j.trans (splice_left _ _ _).symm).paste
      (k.trans (splice_right z (l.legal x a) (r.legal y b) e).symm)⟩
  rintro ⟨x,y⟩ m ⟨u,v⟩ n h
  obtain ⟨a,b,e⟩ := (w x y).mp m
  obtain ⟨c,d,t⟩ := (w u v).mp n
  have h₁ : Same P (splice P (f x) (g y)) (splice P (f u) (g v)) :=
    fun _ y => h _ (live_union.mpr (.inl y))
  have h₂ : Same Q (splice P (f x) (g y)) (splice P (f u) (g v)) :=
    fun _ y => h _ (live_union.mpr (.inr y))
  exact Prod.ext (l.one _ a _ c (((splice_left _ _ _).symm.trans h₁).trans (splice_left _ _ _)))
    (r.one _ b _ d (((splice_right z (l.legal _ a) (r.legal _ b) e).symm.trans h₂).trans
      (splice_right z (l.legal _ c) (r.legal _ d) t)))

def slide (t : Pt) (f : α → State) (i : α) := f i ∘ move (-t)

theorem Listing.move (l : Listing P S f) (t : Pt) :
    Listing (relocate t P) S (slide t f) := by
  constructor
  · intro i m
    rw [shift_legal]
    simpa [slide,Function.comp_def] using l.legal i m
  · intro v a
    obtain ⟨i,m,s⟩ := l.onto _ ((shift_legal t _).mp a)
    refine ⟨i,m,?_⟩
    intro w u
    simpa only [slide,Function.comp_apply,move_back] using s _ (shifted_live t u)
  intro i a j b h
  apply l.one _ a _ b
  intro w u
  simpa only [slide,Function.comp_apply,move_cancel] using
    h (Honey.move t w) ((live_shift t w).mpr u)

theorem Fee.slide {k : ℕ} {f : State} {K : Finset V} (t : Pt)
    (d : Fee P f K k) :
    Fee (relocate t P) (f ∘ move (-t)) (K.image (move t)) k := by
  obtain ⟨⟨U,a,b⟩,n⟩ := d
  constructor
  · refine ⟨U.image (move t),⟨?_,?_⟩,card_image_le.trans b⟩
    · intro v h
      obtain ⟨x,m,rfl⟩ := mem_image.mp h
      exact (live_shift _ _).mpr (a.1 x m)
    intro g h y z
    have j := a.2 _ ((shift_legal t _).mp h) (by
      intro v m
      simpa using y _ (mem_image_of_mem _ m)) (by
      intro v m
      simpa using z _ (mem_image_of_mem _ m))
    intro v p
    simpa using j _ (shifted_live t p)
  intro T h
  apply le_trans _ (card_image_le (s:=T) (f:=move (-t)))
  apply n
  constructor
  · intro v u
    obtain ⟨x,m,rfl⟩ := mem_image.mp u
    exact shifted_live t (h.1 _ m)
  intro g x y s
  have a : Legal (relocate t P) (g ∘ move (-t)) := by
    rw [shift_legal]
    simpa [Function.comp_def]
  have j := h.2 _ a (by
    intro v u
    obtain ⟨w,m,rfl⟩ := mem_image.mp u
    simpa using y w m) (fun w m => s _ (mem_image_of_mem _ m))
  intro v p
  simpa using j _ ((live_shift t _).mpr p)

end Hex.Honey.Charge
