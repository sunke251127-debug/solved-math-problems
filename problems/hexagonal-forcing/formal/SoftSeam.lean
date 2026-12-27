import Extend

/-! Pasting lower bounds across a common variable. The colours of
the two extremal ports may differ. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {P Q R : Patch} {k l h n : ℕ} {i o : V} {c d : Bool} {L : V → Prop}

def Flex (P : Patch) (k : ℕ) (o : V) (c : Bool) (L : V → Prop) : Prop :=
  ∀ f, Legal P f → ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
    (∃ v, Live P.C v ∧ g v ≠ f v) ∧
    (g o=c → f o=c) ∧ ∀ v, L v → g v=f v

abbrev Mobile (P : Patch) (k : ℕ) (o : V) (c : Bool) :=
  Flex P k o c (fun _ => False)

def Release (P : Patch) (i o : V) (c d : Bool) (L : V → Prop) : Prop :=
  L i ∧ ∀ f, Legal P f → ∃ g, Legal P g ∧ g i=(!c) ∧
  (g o=d → f o=d) ∧ ∀ v, ¬L v → g v=f v

theorem Flex.need (u : Flex P k o c L) : Need P k := by
  intro f h S t
  obtain ⟨g,a,b,e,_⟩ := u f h S t
  exact ⟨g,a,b,e⟩

structure Merge (P Q R : Patch) (i : V) : Prop where
  lives : ∀ {v}, Live R.C v ↔ Live P.C v ∨ Live Q.C v
  split : ∀ {f}, Legal R f → Legal P f ∧ Legal Q f
  combine : ∀ {f g}, Legal P f → Legal Q g → f i=g i →
    ∃ y, Legal R y ∧ (∀ v, Live P.C v → y v=f v) ∧ ∀ v, Live Q.C v → y v=g v

theorem Merge.mobile (z : Merge P Q R i) (se : Live P.C i) (en : Live Q.C o)
    (a : Mobile P k i c) (b : Flex Q l o d L) (reset : Release Q i o c d L) :
    Mobile R (k+l) o d := by
  intro f h S hS
  obtain ⟨h1,h2⟩ := z.split h
  let guard := fun v => Live P.C v ∨ L v
  let left := S.filter guard
  let right := S.filter fun v => ¬guard v
  have cn : left.card + right.card = S.card := card_filter_add_card_filter_not guard
  by_cases r : right.card < l
  · obtain ⟨g,vg,stable,⟨u,hu,du⟩,weak,st⟩ := b f h2 right r
    obtain ⟨w,vw,lw,rw'⟩ := z.combine h1 vg (st _ reset.1).symm
    refine ⟨w,vw,?_,⟨u,z.lives.mpr (Or.inr hu),by rw [rw' _ hu]; exact du⟩,
      by rw [rw' _ en];exact weak,fun _ e => e.elim⟩
    intro v hv act
    rcases z.lives.mp act with s|t
    · exact lw v s
    rw [rw' _ t]
    by_cases yes : guard v
    · rcases yes with s|m
      · exact (rw' _ t).symm.trans (lw v s)
      · exact st _ m
    · exact stable v (mem_filter.mpr ⟨hv,yes⟩) t
  let project := fun v => if Live P.C v then v else i
  have small : (left.image project).card < k := card_image_le.trans_lt (by omega)
  obtain ⟨g,vg,stable,⟨u,hu,du⟩,weak,_⟩ := a f h1 (left.image project) small
  have pinned (v : V) (hv : v ∈ S) (e : guard v) :
      g (project v) = f (project v) := by
    apply stable _ (mem_image_of_mem _ (mem_filter.mpr ⟨hv,e⟩))
    by_cases z' : Live P.C v
    · rw [show project v=v from if_pos z'];exact z'
    · rw [show project v=i from if_neg z'];exact se
  have adapt : ∃ t, Legal Q t ∧ g i=t i ∧
      (t o=d → f o=d) ∧
      ∀ v ∈ S, ¬Live P.C v → t v=f v := by
    by_cases eq : g i=f i
    · exact ⟨f,h2,eq,id,fun _ _ _ => rfl⟩
    obtain ⟨t,vt,off,low,stay⟩ := reset.2 f h2
    refine ⟨t,vt,?_,low,?_⟩
    · rw [off]
      have ne : g i ≠ c := fun u => eq (u.trans (weak u).symm)
      exact (by decide : ∀ a b : Bool, a ≠ b → a=(!b)) _ _ ne
    · intro v hv nv
      apply stay v
      intro m
      have e := pinned v hv (Or.inr m)
      rw [show project v=i from if_neg nv] at e
      exact eq e
  obtain ⟨t,vt,ident,low,st⟩ := adapt
  obtain ⟨w,vw,lw,rw'⟩ := z.combine vg vt ident
  refine ⟨w,vw,?_,⟨u,z.lives.mpr (Or.inl hu),by rw [lw _ hu];exact du⟩,
    by rw [rw' _ en];exact low,fun _ e => e.elim⟩
  intro v hv act
  by_cases s : Live P.C v
  · rw [lw _ s]
    have e := pinned v hv (Or.inl s)
    rwa [show project v=v from if_pos s] at e
  · rw [rw' _ ((z.lives.mp act).resolve_left s)]
    exact st _ hv s
end Hex.Honey
