import PadShift

/-! A two-cell interface, carrying an extremal variable that may
only become inactive. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

variable {a t : Tab} {j : ℕ} {E F : Pt → Prop}

structure Ribbon (P : Patch) (h k j : ℕ) (a : Tab) (c : Bool) (E : Pt → Prop) : Prop where
  size : Sized P h
  pm : Perfect P
  count : Centers P.C j
  shape : WithinBand P.C E
  port : Port P a.cells a.node
  flex : Mobile P k a.node c

structure Adapter (Q : Patch) (n l : ℕ) (a t : Tab) (c b : Bool) (E : Pt → Prop) : Prop where
  size : Sized Q n
  pm : Perfect Q
  start : Port Q a.cells a.node
  finish : Port Q t.cells t.node
  sealed : Sealed Q a.cells
  flat : a.correct
  over : ∀ {P}, WithinBand P.C E → Overlap P Q a.cells
  bend : ∃ L, Flex Q l t.node b L ∧ Release Q a.node t.node c b L

theorem Ribbon.slide (x : Ribbon P h k j a c E) (v : Pt)
    (y : ∀ p, E p → F (p+v)) : Ribbon (relocate v P) h k j (a.slide v) c F := by
  refine ⟨x.size.slide v,shift_perfect _ x.pm,x.count.slide v,?_,x.port.slide _,?_⟩
  · intro u m
    simpa only [sub_add_cancel] using y (u-v) (x.shape _ m)
  rw [a.moved]
  exact x.flex.slide v

theorem Ribbon.attach (x : Ribbon P h k j a c E) (y : Adapter Q n l a t c b E) :
    Sized (weld P Q a.cells) (h+n-2) ∧ Perfect (weld P Q a.cells) ∧
      Port (weld P Q a.cells) t.cells t.node ∧ Mobile (weld P Q a.cells) (k+l) t.node b := by
  have d := y.over x.shape
  have l := d.merge x.port y.start y.sealed x.pm y.pm
  obtain ⟨L,u,w⟩ := y.bend
  have e := a.size y.flat
  have s := d.size x.port y.start x.size y.size (a.flat y.flat) e.ge
  rw [e] at s
  exact ⟨s,d.perfect x.port y.sealed x.pm y.pm,Overlap.port l rfl y.finish,
    l.mobile x.port.here y.finish.here x.flex u w⟩

theorem Ribbon.more (x : Ribbon P h k j a c E) (y : Adapter Q n l a t c b E)
    (m : ∀ w, E w → F w) (s : WithinBand Q.C F) (f : FullAt Q.C u) (z : ¬ E u) :
    Ribbon (weld P Q a.cells) (h+n-2) (k+l) (j+1) t b F := by
  obtain ⟨r,p,b,w⟩ := x.attach y
  exact ⟨r,p,x.count.add f (fun q => z (x.shape _ q)),
    fun v g => g.elim (fun q => m v (x.shape v q)) (s v),b,w⟩

structure EndPatch (P : Patch) (h k j : ℕ) (u : Pt) : Prop where
  size : Sized P h
  pm : Perfect P
  count : Centers P.C j
  need : Need P k
  last : lineEnd P.C u
  pair : P.M u u

def Layout.Exit (T : Layout n) (u : Pt) :=
  (∃ i, T.cell i=u) ∧ ∀ i, (T.cell i).1 ≤ u.1 ∧ ((T.cell i).1=u.1 → (T.cell i).2 ≤ u.2)

theorem Layout.exit_ok {T : Layout n} (y : T.Exit u) : lineEnd T.inside u := by
  refine ⟨y.1,?_⟩
  rintro _ ⟨i,rfl⟩
  exact y.2 i

theorem Ribbon.end_at (x : Ribbon P h k j a c E) (y : Adapter Q n l a t c b E)
    (m : ∀ w, E w → w.1 < u.1) (s : lineEnd Q.C u) (e : Q.M u u) :
    EndPatch (weld P Q a.cells) (h+n-2) (k+l) j u := by
  obtain ⟨r,p,_,w⟩ := x.attach y
  have count : Centers (union P.C Q.C) j := x.count.mono fun _ b => Or.inl b
  refine ⟨r,p,count,w.need,⟨Or.inr s.1,?_⟩,Or.inr ⟨e,?_⟩⟩
  · rintro v (h|h)
    · have := m _ (x.shape v h)
      omega
    exact s.2 v h
  intro g
  have v : Live P.C (B u) := g.widen (S:=areaOf a.cells) x.port.inside
  obtain ⟨p,q,⟨r,h,d,rfl,rfl⟩,o⟩ := v
  have l : u=r+(offsets d).1 := by simpa [B,W] using o
  have t := m _ (x.shape r h)
  have b := (bounds d).1
  unfold inRange at b
  rw [l,Prod.fst_add] at t
  omega

end Hex.Honey
