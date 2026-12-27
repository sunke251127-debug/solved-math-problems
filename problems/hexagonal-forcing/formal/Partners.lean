import ChartEdge

/-! Transport a perfect matching without choosing a preferred side. -/
namespace Hex.Honey
open Finset
def Partners (A : Finset Pt) (R : V → V → Prop) :=
  (∀ v w, R v w → Touch A v w) ∧ (∀ v ∈ verts A, ∃ w, R v w) ∧
  (∀ v w, R v w → R w v) ∧ ∀ v x y, R v x → R v y → x=y

theorem partners_iff (A : Finset Pt) : HasPerfect A ↔ ∃ R, Partners A R := by
  constructor
  · rintro ⟨M,h⟩
    let R := fun v w : V => v.1 ≠ w.1 ∧ if v.1 then M v.2 w.2 else M w.2 v.2
    refine ⟨R,?_,?_,?_,?_⟩
    · rintro ⟨c,p⟩ ⟨d,q⟩ g
      cases c <;> cases d <;> simp [R] at g
      · exact touch_edge_iff.mpr ⟨q,p,h.adjacent _ _ g,.inr ⟨rfl,rfl⟩⟩
      · exact touch_edge_iff.mpr ⟨p,q,h.adjacent _ _ g,.inl ⟨rfl,rfl⟩⟩
    · intro v m
      obtain ⟨p,q,e,l⟩ := (live_repr A v).mp m
      obtain ⟨⟨b,f⟩,a,g⟩ := h.cover _ _ e
      rcases l with rfl|rfl
      · exact ⟨W b,by simp [R,B,W];exact f⟩
      · exact ⟨B a,by simp [R,B,W];exact g⟩
    · rintro ⟨c,p⟩ ⟨d,q⟩
      cases c <;> cases d <;> simp [R]
    · rintro ⟨c,p⟩ ⟨d,q⟩ ⟨e,r⟩ a b
      cases c <;> cases d <;> cases e <;> simp [R] at a b ⊢
      · exact h.right _ _ _ a b
      · exact h.left _ _ _ a b
  rintro ⟨R,a,b,c,d⟩
  have left (p v) (h : R (B p) v) : ∃ q, v=W q := by
    obtain ⟨x,y,_,g⟩ := touch_edge_iff.mp (a _ _ h)
    rcases g with t|t
    · exact ⟨_,t.2⟩
    · exact Bool.noConfusion (congrArg Prod.fst t.1)
  have right (q v) (h : R (W q) v) : ∃ p, v=B p := by
    obtain ⟨x,y,_,g⟩ := touch_edge_iff.mp (a _ _ h)
    rcases g with t|t
    · exact Bool.noConfusion (congrArg Prod.fst t.1)
    · exact ⟨_,t.2⟩
  refine ⟨fun p q => R (B p) (W q),?_,?_,?_,?_⟩
  · intro p q h
    obtain ⟨x,y,e,g⟩ := touch_edge_iff.mp (a (B p) (W q) h)
    rcases g with t|t
    · have f : p=x := congrArg Prod.snd t.1
      have k : q=y := congrArg Prod.snd t.2
      exact f.symm ▸ k.symm ▸ e
    exact Bool.noConfusion (congrArg Prod.fst t.1)
  · intro p q h
    obtain ⟨u,f⟩ := b (B p) ((live_repr ..).mpr (black h))
    obtain ⟨v,g⟩ := b (W q) ((live_repr ..).mpr (white h))
    obtain ⟨i,rfl⟩ := left _ _ f
    obtain ⟨j,rfl⟩ := right _ _ g
    exact ⟨⟨_,f⟩,_,c _ _ g⟩
  · intro p q r f g
    exact congrArg Prod.snd (d (B p) (W q) (W r) f g)
  · intro p q r f g
    exact congrArg Prod.snd (d (W r) (B p) (B q) (c _ _ f) (c _ _ g))

theorem Chart.perfect {c : Bool} (F : Chart c) {A : Finset Pt} (h : HasPerfect A) :
    HasPerfect (A.image F.f) := by
  obtain ⟨R,a,b,d,e⟩ := (partners_iff _).mp h
  refine (partners_iff _).mpr ⟨fun x y => R (F.inverse.point x) (F.inverse.point y),?_,?_,
    fun _ _ n => d _ _ n,fun _ _ _ m n => F.inverse.point_inj (e _ _ _ m n)⟩
  · intro x y g
    simpa only [F.repoint] using F.touch (a _ _ g)
  intro x m
  rw [← F.verts_image] at m
  obtain ⟨y,h,rfl⟩ := mem_image.mp m
  obtain ⟨u,k⟩ := b _ h
  exact ⟨F.point u,by simpa only [F.unpoint]⟩

end Hex.Honey
