import SoftSeam
import Joint

/-! Overlap on a whole matching-closed subpatch. We keep the left
matching at the interface and the right matching elsewhere. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {P Q R : Patch} {k l h n : ℕ} {i o : V} {c d : Bool} {L : V → Prop}
variable {D A B' : Finset Pt} {S T : Cells} {v : V}

abbrev areaOf (A : Finset Pt) : Cells := fun u => u ∈ A

theorem Live.widen (a : ∀ p, S p → T p) (b : Live S v) : Live T v := by
  obtain ⟨p,q,⟨u,w,d,t⟩,e⟩ := b
  exact ⟨p,q,⟨u,a u w,d,t⟩,e⟩

structure Port (P : Patch) (D : Finset Pt) (i : V) : Prop where
  inside : ∀ u ∈ D, P.C u
  value : Live (areaOf D) i
  equal : ∀ {f}, Legal P f → ∀ {v}, Live (areaOf D) v → f v=f i

theorem Port.here (p : Port P D i) : Live P.C i :=
  p.value.widen (S:=areaOf D) p.inside

def weld (P Q : Patch) (D : Finset Pt) : Patch :=
  ⟨union P.C Q.C,fun p q => P.M p q ∨ (Q.M p q ∧ ¬ Live (areaOf D) (B p))⟩

structure Overlap (P Q : Patch) (D : Finset Pt) : Prop where
  points : ∀ {u}, P.C u → Q.C u → u ∈ D
  common : ∀ {v}, Live P.C v → Live Q.C v → Live (areaOf D) v

def Sealed (Q : Patch) (D : Finset Pt) :=
  ∀ {p q}, Q.M p q → (Live (areaOf D) (B p) ↔ Live (areaOf D) (W q))

namespace Overlap
theorem perfect (z : Overlap P Q D) (a : Port P D i) (b : Sealed Q D)
    (p : Perfect P) (q : Perfect Q) : Perfect (weld P Q D) := by
  have notB {x y r} (e : P.M x y) (f : Q.M x r) (n : ¬ Live (areaOf D) (B x)) : False :=
    n (z.common (black (p.adjacent _ _ e)) (black (q.adjacent _ _ f)))
  have notW {x y r} (e : P.M x y) (f : Q.M r y) (n : ¬ Live (areaOf D) (B r)) : False :=
    n ((b f).mpr (z.common (white (p.adjacent _ _ e)) (white (q.adjacent _ _ f))))
  constructor
  · rintro x y (e|⟨e,_⟩)
    · exact edge_union.mpr (Or.inl (p.adjacent _ _ e))
    exact edge_union.mpr (Or.inr (q.adjacent _ _ e))
  · intro x y h
    rcases edge_union.mp h with u|u
    · obtain ⟨⟨_,e⟩,⟨_,f⟩⟩ := p.cover _ _ u
      exact ⟨⟨_,Or.inl e⟩,⟨_,Or.inl f⟩⟩
    obtain ⟨⟨r,e⟩,⟨s,f⟩⟩ := q.cover _ _ u
    constructor
    · by_cases w : Live (areaOf D) (B x)
      · have t : Live P.C (B x) := w.widen (S:=areaOf D) a.inside
        obtain ⟨m,g,hit,j⟩ := t
        have v : x=m := by simpa [B,W] using j
        subst m
        obtain ⟨d,j⟩ := (p.cover _ _ hit).1
        exact ⟨d,Or.inl j⟩
      exact ⟨r,Or.inr ⟨e,w⟩⟩
    by_cases w : Live (areaOf D) (B s)
    · have t : Live P.C (W y) := ((b f).mp w).widen (S:=areaOf D) a.inside
      obtain ⟨m,g,l,j⟩ := t
      have v : y=g := by simpa [B,W] using j
      subst g
      obtain ⟨d,j⟩ := (p.cover _ _ l).2
      exact ⟨d,Or.inl j⟩
    exact ⟨s,Or.inr ⟨f,w⟩⟩
  · rintro _ _ _ (e|⟨e,w⟩) (f|⟨f,y⟩)
    · exact p.left _ _ _ e f
    · exact (notB e f y).elim
    · exact (notB f e w).elim
    exact q.left _ _ _ e f
  · rintro _ _ _ (e|⟨e,w⟩) (f|⟨f,y⟩)
    · exact p.right _ _ _ e f
    · exact (notW e f y).elim
    · exact (notW f e w).elim
    exact q.right _ _ _ e f

theorem merge (z : Overlap P Q D) (a : Port P D i) (g : Port Q D i)
    (b : Sealed Q D) (p : Perfect P) (q : Perfect Q) :
    Merge P Q (weld P Q D) i := by
  refine ⟨live_union,fun {f} h => ?_,fun {f t} x y e => ?_⟩
  · have u : Legal P f :=
      ⟨fun _ _ s => h.1 _ _ (edge_union.mpr (Or.inl s)),fun _ _ s => h.2 _ _ (Or.inl s)⟩
    refine ⟨u,fun _ _ s => h.1 _ _ (edge_union.mpr (Or.inr s)),fun r s m => ?_⟩
    by_cases t : Live (areaOf D) (B r)
    · exact (a.equal u t).trans (a.equal u ((b m).mp t)).symm
    exact h.2 _ _ (Or.inr ⟨m,t⟩)
  let u := fun v => if Live P.C v then f v else t v
  have l : ∀ v, Live P.C v → u v=f v := fun _ w => if_pos w
  have r : ∀ v, Live Q.C v → u v=t v := by
    intro v w
    by_cases d : Live P.C v
    · have h := z.common d w
      exact (l v d).trans ((a.equal x h).trans (e.trans (g.equal y h).symm))
    exact if_neg d
  have s := legal_paste.mpr ⟨x.eqOn p l,y.eqOn q r⟩
  exact ⟨u,⟨s.1,fun _ _ w => s.2 _ _ (w.imp id And.left)⟩,l,r⟩
end Overlap

end Hex.Honey
