import Honey
namespace Hex.Honey
open Finset
variable {S : Cells} {n : ℕ} {P : Patch}

theorem Disk.size (d : Disk S n) : ∃ A : Finset Pt, A.card=n ∧ ∀ a, a ∈ A ↔ S a := by
  induction d with
  | one p => exact ⟨{p},card_singleton _,fun a => mem_singleton⟩
  | @grow S n _ p fresh _ ih =>
    obtain ⟨A,m,k⟩ := ih
    have f : p ∉ A := fun h => fresh ((k _).mp h)
    exact ⟨insert p A,by rw [card_insert_of_notMem f,m],
      by intro a;rw [mem_insert,k,or_comm]⟩
  | translate _ t ih =>
    obtain ⟨A,m,k⟩ := ih
    refine ⟨A.image (fun p => p+t),?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h),m]
    · intro a
      rw [mem_image]
      constructor
      · rintro ⟨p,h,rfl⟩
        simpa only [shift,add_sub_cancel_right] using (k p).mp h
      · intro h
        exact ⟨a-t,(k _).mpr h,sub_add_cancel _ _⟩
  | join _ _ o s t ih jh =>
    obtain ⟨A,m,k⟩ := ih
    obtain ⟨D,r,g⟩ := jh
    have e : Disjoint A D := by
      rw [disjoint_left]
      intro a ha hb
      have := (s.2 a ((k _).mp ha)).1
      have := (t.2 a ((g _).mp hb)).1
      omega
    exact ⟨A ∪ D,by rw [card_union_of_disjoint e,m,r],
      by intro a;rw [mem_union,k,g];rfl⟩

def Named (P : Patch) (M : Finset (Pt × Pt)) : Prop :=
  ∀ p q, (p,q) ∈ M ↔ P.M p q

theorem matchList (d : Disk P.C n) (t : Perfect P) :
    ∃ M, Named P M := by
  classical
  obtain ⟨A,_,a⟩ := d.size
  let E := (A ×ˢ (univ : Finset (Fin 6))).image
    (fun z => (z.1+(offsets z.2).1,z.1+(offsets z.2).2))
  refine ⟨E.filter (fun z => P.M z.1 z.2),?_⟩
  intro p q
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨v,r,j,rfl,rfl⟩ := t.adjacent _ _ h
  exact mem_image.mpr ⟨(v,j),mem_product.mpr ⟨(a v).mpr r,mem_univ _⟩,rfl⟩

def Independent (C : Cells) (X : Finset V) :=
  (∀ v ∈ X, Live C v) ∧ ∀ p q, Edge C p q → B p ∈ X → W q ∉ X
def Maximum (C : Cells) (X : Finset V) :=
  Independent C X ∧ ∀ Y, Independent C Y → Y.card ≤ X.card
def Witness (C : Cells) (k : ℕ) :=
  ∃ X A : Finset V, Maximum C X ∧ A ⊆ X ∧ A.card ≤ k ∧ ∀ Y, Maximum C Y → A ⊆ Y → Y=X

def takeOne (f : State) (e : Pt × Pt) : V :=
  if f (B e.1) then B e.1 else W e.2
def selected (M : Finset (Pt × Pt)) (f : State) : Finset V := M.image (takeOne f)
def truth (X : Finset V) : State := fun v => if v ∈ X then v.1 else !v.1

variable {M : Finset (Pt × Pt)} {X : Finset V} {f : State}

theorem selected_size (t : Perfect P) (w : Named P M) (g : State) :
    (selected M g).card = M.card := by
  apply card_image_iff.mpr
  rintro ⟨a,b⟩ h ⟨c,d⟩ r eq
  have m := (w a b).mp h
  have n := (w c d).mp r
  by_cases ha : g (B a)=true <;> by_cases hc : g (B c)=true <;>
    simp [takeOne,ha,hc] at eq <;> simp [B,W] at eq
  · subst c
    exact Prod.ext rfl (t.left a _ _ m n)
  · subst d
    exact Prod.ext (t.right _ _ b m n) rfl

theorem independent_sub (t : Perfect P) (w : Named P M) (h : Independent P.C X) :
    X ⊆ selected M (truth X) := by
  intro v hv
  obtain ⟨p,q,e,rfl|rfl⟩ := h.1 v hv
  · obtain ⟨b,m⟩ := (t.cover _ _ e).1
    exact mem_image.mpr ⟨(p,b),(w _ _).mpr m,by
      have e : truth X (B p)=true := by unfold truth; rw [if_pos hv];rfl
      simp [takeOne,e]⟩
  · obtain ⟨a,m⟩ := (t.cover _ _ e).2
    have no : B a ∉ X := fun b => h.2 _ _ (t.adjacent _ _ m) b hv
    exact mem_image.mpr ⟨(a,q),(w _ _).mpr m,by
      have e : truth X (B a)=false := by unfold truth; rw [if_neg no];rfl
      simp [takeOne,e]⟩

theorem selected_iff (t : Perfect P) (w : Named P M) (h : Legal P f) (v : V) :
    v ∈ selected M f ↔ Live P.C v ∧ f v=v.1 := by
  constructor
  · intro hv
    obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp hv
    have e := (w _ _).mp m
    by_cases z : f (B a)=true
    · rw [show takeOne f (a,b)=B a by simp [takeOne,z]]
      exact ⟨black (t.adjacent _ _ e),z⟩
    · rw [show takeOne f (a,b)=W b by simp [takeOne,z]]
      exact ⟨white (t.adjacent _ _ e),(h.2 _ _ e).symm.trans (Bool.eq_false_iff.mpr z)⟩
  · rintro ⟨⟨p,q,e,rfl|rfl⟩,u⟩
    · obtain ⟨b,m⟩ := (t.cover _ _ e).1
      change f (B p)=true at u
      exact mem_image.mpr ⟨(p,b),(w _ _).mpr m,by simp [takeOne,u]⟩
    · obtain ⟨a,m⟩ := (t.cover _ _ e).2
      change f (W q)=false at u
      have no := (h.2 _ _ m).trans u
      exact mem_image.mpr ⟨(a,q),(w _ _).mpr m,by simp [takeOne,no]⟩

end Hex.Honey
