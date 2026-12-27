import Observations

/-! The cost of gluing two binary families on one bit is given
by a minimum of two sums. No assertion of independent flippability
at different ports is needed here. -/
namespace Hex.Honey.Charge
open Finset
open scoped Classical
variable {P Q : Patch} {f g h : State} {K S L R : Finset V} {i : Pt}
  {x y u v : ℕ}

theorem components (p : Perfect P) (q : Perfect Q) (z : Seam P Q i)
    (a : Active Q K) (t : Test (paste P Q) f K S) (b : Active P L) (c : Active Q R)
    (s : S ⊆ L ∪ R) (l : Legal P g) (r : Legal Q h)
    (m : On L g f) (n : On R h f) (e : On K h f) (y : g (B i)=h (B i)) :
    Same P g f ∧ Same Q h f := by
  obtain ⟨j,v,eg,eh⟩ := combine p q z l r y
  have o := t.2 j v (fun x u => (eh _ (a _ u)).trans (e x u)) (by
    intro w k
    rcases mem_union.mp (s k) with k|k
    · exact (eg _ (b _ k)).trans (m _ k)
    · exact (eh _ (c _ k)).trans (n _ k))
  exact ⟨fun x d => (eg _ d).symm.trans (o x (live_union.mpr (.inl d))),
    fun x d => (eh _ d).symm.trans (o x (live_union.mpr (.inr d)))⟩

theorem separate_cost (p : Perfect P) (q : Perfect Q) (z : Seam P Q i)
    (a : Active Q K) (t : Test (paste P Q) f K S) (b : Active P L) (c : Active Q R)
    (s : S ⊆ L ∪ R) (h : Legal (paste P Q) f) :
    Test P f {B i} L ∧ Test Q f (insert (B i) K) R ∧
      (Test P f ∅ L ∨ Test Q f K R) := by
  obtain ⟨w,d⟩ := legal_paste.mp h
  have left : Test P f {B i} L :=
    ⟨b,fun _ v o m => (components p q z a t b c s v d m (fun _ _ => rfl)
      (fun _ _ => rfl) (on_one.mp o)).1⟩
  have right : Test Q f (insert (B i) K) R :=
    ⟨c,fun _ v o m => (components p q z a t b c s w v (fun _ _ => rfl) m
      (on_more.mp o).2 (on_more.mp o).1.symm).2⟩
  refine ⟨left,right,?_⟩
  by_contra! no
  have u := (not_and.mp no.1) b
  have v := (not_and.mp no.2) c
  push Not at u v
  obtain ⟨l,j,_,x,t1⟩ := u
  obtain ⟨r,k,o,y,t2⟩ := v
  have g : l (B i) ≠ f (B i) := fun w => t1 (left.2 _ j (on_one.mpr w) x)
  have h : r (B i) ≠ f (B i) := fun w => t2 (right.2 _ k (on_more.mpr ⟨w,o⟩) y)
  have e : l (B i)=r (B i) :=
    (show ∀ a b c : Bool, a ≠ c → b ≠ c → a=b by decide) _ _ _ g h
  exact t1 (components p q z a t b c s j k x y o e).1

theorem seam_cost (p : Perfect P) (q : Perfect Q) (z : Seam P Q i)
    (a : Active Q K) (h : Legal (paste P Q) f)
    (l : Fee P f ∅ x) (l' : Fee P f {B i} y) (r : Fee Q f K u)
    (r' : Fee Q f (insert (B i) K) v) : Fee (paste P Q) f K (min (x+v) (y+u)) := by
  constructor
  · rcases le_total (x+v) (y+u) with e|e
    · obtain ⟨S,g,t⟩ := l.1
      obtain ⟨T,w,b⟩ := r'.1
      rw [min_eq_left e]
      exact ⟨_,g.left w (black (p.adjacent _ _ z.mp)),
        (card_union_le _ _).trans (Nat.add_le_add t b)⟩
    obtain ⟨S,g,t⟩ := l'.1
    obtain ⟨T,w,b⟩ := r.1
    rw [min_eq_right e]
    exact ⟨_,g.right w (black (q.adjacent _ _ z.mq)),
      (card_union_le _ _).trans (Nat.add_le_add t b)⟩
  intro S t
  let L := S.filter (Live P.C)
  let R := S.filter fun x => ¬Live P.C x
  have d : L.card+R.card=S.card := card_filter_add_card_filter_not _
  have b : Active P L := fun _ e => (mem_filter.mp e).2
  have c : Active Q R := by
    intro u e
    obtain ⟨m,n⟩ := mem_filter.mp e
    exact (live_union.mp (t.1 _ m)).resolve_left n
  have s : S ⊆ L ∪ R := by
    intro u g
    by_cases z : Live P.C u
    · exact mem_union_left _ (mem_filter.mpr ⟨g,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,z⟩)
  obtain ⟨m,n,w⟩ := separate_cost p q z a t b c s h
  rw [← d]
  exact w.elim (fun v => min_le_of_left_le (Nat.add_le_add (l.2 _ v) (r'.2 _ n)))
    (fun v => min_le_of_right_le (Nat.add_le_add (l'.2 _ m) (r.2 _ v)))

end Hex.Honey.Charge
