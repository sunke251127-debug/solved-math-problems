import Honey
namespace Hex.Honey

def inRange (d : Pt) : Prop :=
  -1 ≤ d.1 ∧ d.1 ≤ 0 ∧ (d.1=0 → d.2 ≤ 0) ∧ (d.1 = -1 → 0 ≤ d.2)

theorem bounds : ∀ d : Fin 6, inRange (offsets d).1 ∧ inRange (offsets d).2 := by
  unfold inRange
  decide +kernel

theorem limits {S : Cells} {v : V} (h : Live S v) :
    ∃ a b : Pt, S a ∧ inRange b ∧ v.2=a+b := by
  obtain ⟨p,q,⟨a,k,d,rfl,rfl⟩,e⟩ := h
  rcases e with rfl|rfl
  · exact ⟨a,_,k,(bounds d).1,rfl⟩
  · exact ⟨a,_,k,(bounds d).2,rfl⟩

theorem crossing {S T : Cells} {o : Pt} (a : lineEnd S o) (b : lineStart T o)
    {v} (l : Live S v) (r : Live T v) : v = B o ∨ v = W o := by
  obtain ⟨p,d,h,⟨d1,d2,d3,d4⟩,u⟩ := limits l
  obtain ⟨q,e,g,⟨e1,e2,e3,e4⟩,w⟩ := limits r
  obtain ⟨l1,l2⟩ := a.2 p h
  obtain ⟨r1,r2⟩ := b.2 q g
  have dx := congrArg Prod.fst (u.symm.trans w)
  have dy := congrArg Prod.snd (u.symm.trans w)
  simp only [Prod.fst_add,Prod.snd_add] at dx dy
  have eq : v.2=o := by
    rw [u]
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega
  rcases v with ⟨c,k⟩
  change k=o at eq
  subst k
  cases c
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem cut {S T : Cells} {o : Pt} (a : lineEnd S o) (b : lineStart T o)
    {p q} (u : S p) (v : T q) (d : Fin 6) (eq : q=p+dir d) :
    p=o ∧ q=o+x := by
  have k : ∀ i, (dir i).1 ≤ 1 ∧ ((dir i).1=1 → (dir i).2 ≤ 0) := by decide +kernel
  obtain ⟨u1,u2⟩ := a.2 p u
  obtain ⟨v1,v2⟩ := b.2 q v
  have t := k d
  have dx := congrArg Prod.fst eq
  have dy := congrArg Prod.snd eq
  simp only [Prod.fst_add,Prod.snd_add] at dx dy
  obtain ⟨k1,k2⟩ := t
  have u3 := u2 (by omega)
  have v3 := v2 (by omega)
  have k3 := k2 (by omega)
  constructor
  · ext <;> omega
  · ext <;> simp only [x,Prod.fst_add,Prod.snd_add,add_zero] <;> omega

variable {P Q : Patch} {o : Pt}
structure Seam (P Q : Patch) (o : Pt) : Prop where
  sp : lineEnd P.C o
  sq : lineStart Q.C o
  mp : P.M o o
  mq : Q.M o o

theorem Seam.perfect (z : Seam P Q o) (a : Perfect P) (b : Perfect Q) :
    Perfect (paste P Q) := by
  have apartB (p q u) (h : P.M p q) (g : Q.M p u) : q=u := by
    have e := crossing z.sp z.sq (black (a.adjacent _ _ h)) (black (b.adjacent _ _ g))
    have l : p=o := by simpa [B,W] using e
    subst p
    exact (a.left _ _ _ h z.mp).trans (b.left _ _ _ z.mq g)
  have apartW (q p u) (h : P.M p q) (g : Q.M u q) : p=u := by
    have e := crossing z.sp z.sq (white (a.adjacent _ _ h)) (white (b.adjacent _ _ g))
    have l : q=o := by simpa [B,W] using e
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

end Hex.Honey
