import Extend
import DiskFlat
namespace Hex.Honey
open Finset
variable {P Q : Patch} {i j o : Pt} {k l h r : ℕ}

/-- Arbitrarily oriented seam with exactly two incident shared vertices. -/
structure Joint (P Q : Patch) (i j : Pt) : Prop where
  mp : P.M i j
  mq : Q.M i j
  inter : ∀ {v}, Live P.C v → Live Q.C v → v=B i ∨ v=W j

theorem Joint.perfect (z : Joint P Q i j) (a : Perfect P) (b : Perfect Q) :
    Perfect (paste P Q) := by
  have apartB (p q u) (h : P.M p q) (g : Q.M p u) : q=u := by
    have e := z.inter (black (a.adjacent _ _ h)) (black (b.adjacent _ _ g))
    have l : p=i := by simpa [B,W] using e
    subst p
    exact (a.left _ _ _ h z.mp).trans (b.left _ _ _ z.mq g)
  have apartW (q p u) (h : P.M p q) (g : Q.M u q) : p=u := by
    have e := z.inter (white (a.adjacent _ _ h)) (white (b.adjacent _ _ g))
    have l : q=j := by simpa [B,W] using e
    subst q
    exact (a.right _ _ _ h z.mp).trans (b.right _ _ _ z.mq g)
  constructor
  · rintro p q (h|h)
    · exact edge_union.mpr (Or.inl (a.adjacent _ _ h))
    · exact edge_union.mpr (Or.inr (b.adjacent _ _ h))
  · intro p q h
    rcases edge_union.mp h with h|h
    · obtain ⟨⟨u,r⟩,⟨v,s⟩⟩ := a.cover _ _ h
      exact ⟨⟨u,Or.inl r⟩,⟨v,Or.inl s⟩⟩
    · obtain ⟨⟨u,r⟩,⟨v,s⟩⟩ := b.cover _ _ h
      exact ⟨⟨u,Or.inr r⟩,⟨v,Or.inr s⟩⟩
  · rintro p q u (h|h) (g|g)
    · exact a.left _ _ _ h g
    · exact apartB p q u h g
    · exact (apartB p u q g h).symm
    · exact b.left _ _ _ h g
  · rintro p u q (h|h) (g|g)
    · exact a.right _ _ _ h g
    · exact apartW q p u h g
    · exact (apartW q u p g h).symm
    · exact b.right _ _ _ h g

theorem Joint.combine {f g : State} (p : Perfect P) (q : Perfect Q)
    (z : Joint P Q i j) (a : Legal P f) (b : Legal Q g)
    (same : f (B i) = g (B i)) :
    ∃ h, Legal (paste P Q) h ∧ (∀ v, Live P.C v → h v=f v) ∧
      ∀ v, Live Q.C v → h v=g v := by
  classical
  let h := fun v => if Live P.C v then f v else g v
  have ha : ∀ v, Live P.C v → h v=f v := fun _ e => if_pos e
  have hb : ∀ v, Live Q.C v → h v=g v := by
    intro v e
    by_cases u : Live P.C v
    · rw [ha v u]
      rcases z.inter u e with rfl|rfl
      · exact same
      · rw [← a.2 _ _ z.mp,← b.2 _ _ z.mq,same]
    · exact if_neg u
  exact ⟨h,legal_paste.mpr ⟨a.eqOn p ha,b.eqOn q hb⟩,ha,hb⟩


def Sized (P : Patch) (n : ℕ) :=
  ∃ A : Finset Pt, A.card=n ∧ P.C=(fun p => p ∈ A) ∧ Flat A

theorem Joint.size (z : Joint P Q i j) (p : Perfect P) (q : Perfect Q)
    (a : Sized P h) (b : Sized Q r) : Sized (paste P Q) (h+r) := by
  obtain ⟨A,rfl,ca,fa⟩ := a
  obtain ⟨D,rfl,cd,fd⟩ := b
  have ei := p.adjacent _ _ z.mp
  have ej := q.adjacent _ _ z.mq
  have cross (v) : v ∈ verts A ∩ verts D ↔ v=B i ∨ v=W j := by
    rw [mem_inter,live_repr,live_repr,← ca,← cd]
    constructor
    · exact fun h => z.inter h.1 h.2
    · rintro (rfl|rfl)
      · exact ⟨black ei,black ej⟩
      · exact ⟨white ei,white ej⟩
  have apart : Disjoint A D := by
    rw [disjoint_left]
    intro u ma md
    have t (d : Fin 6) : u+(offsets d).1=i := by
      have hh := (cross (B (u+(offsets d).1))).mp
        (mem_inter.mpr ⟨(live_repr _ _).mpr (black (q:=u+(offsets d).2) ⟨u,ma,d,rfl,rfl⟩),
                          (live_repr _ _).mpr (black (q:=u+(offsets d).2) ⟨u,md,d,rfl,rfl⟩)⟩)
      simpa [B,W] using hh
    have w := add_left_cancel ((t 1).trans (t 4).symm)
    exact (show (offsets 1).1 ≠ (offsets 4).1 by decide) w
  have two : tips A D=2 := by
    have eq : verts A ∩ verts D={B i,W j} := by ext v;rw [cross,mem_insert,mem_singleton]
    simp [tips,eq,B,W]
  have one : segs A D=1 := by
    have eq : edges A ∩ edges D={(i,j)} := by
      ext ⟨u,v⟩
      rw [mem_inter,mem_singleton,edge_repr,edge_repr,← ca,← cd]
      constructor
      · rintro ⟨a,b⟩
        have s := z.inter (black a) (black b)
        have t := z.inter (white a) (white b)
        simp [B,W] at s t
        rw [s,t]
      · rintro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨ei,ej⟩
    rw [segs,eq,card_singleton]
  exact ⟨A ∪ D,card_union_of_disjoint apart,by
    change union P.C Q.C=_
    rw [ca,cd];funext p; simp [union],
    fa.unite fd apart (by rw [joinN,two,one]) (by omega)⟩

end Hex.Honey
