import Four
namespace Hex.Honey
open Finset

structure Fold (m : Mask) (g : I) : Prop where
  on0 : m g=true
  on1 : m (g+1)=true
  off2 : m (g+2)=false
  off3 : m (g+3)=false
  off4 : m (g+4)=false
  off5 : m (g+5)=false

theorem fold_of_skips {m : Mask} {g : I} (t : ∃ i, turn m i=true)
    (j : skip m (g+3)=true) (k : skip m (g+4)=true) : Fold m g := by
  obtain ⟨i,h⟩ := t
  have f := (show ∀ i g : I, (g+3=i+3 ∨ g+3=i+4) → (g+4=i+3 ∨ g+4=i+4) → i=g by
    decide +kernel) i g (skip_pair _ i h j) (skip_pair _ i h k)
  subst i
  simp only [turn,Bool.and_eq_true] at h
  simp only [skip,freeAt,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    (show ∀ i : I, i+3-1=i+2 by decide +kernel),(show ∀ i : I, i+4-1=i+3 by decide +kernel),
    (show ∀ i : I, i+4+1=i+5 by decide +kernel)] at j k
  exact ⟨h.1,h.2,j.1.1,j.2.1,k.2.1,k.2.2⟩

theorem first_mark {m : Mask} {g : I} {c : Bool} (h : runs m c) (f : Fold m g) :
    c=(!tint g) := by
  rw [← diff_tint]
  exact (h.2.2 (g+1) (by
    rw [(show ∀ i : I, i+1+1=i+2 by decide +kernel),f.on1,f.off2];decide)).symm

abbrev leafL (p : Pt) (g : I) := p+dir (g+1)
abbrev leafR (p : Pt) (g : I) := p+dir (g+2)

theorem leaf_backL (p : Pt) (g : I) : leafL p g+dir (g+4)=p := by
  rw [leafL,← show g+1+3=g+4 from (show ∀ j : I, j+1+3=j+4 by decide +kernel) _,opposite_dir]
theorem leaf_backR (p : Pt) (g : I) : leafR p g+dir (g+5)=p := by
  rw [leafR,← show g+2+3=g+5 from (show ∀ j : I, j+2+3=j+5 by decide +kernel) _,opposite_dir]
theorem between_leaves (p : Pt) (g : I) : leafL p g+dir (g+3)=leafR p g := by
  have h := dir_pair p (g+1)
  rw [(show ∀ i : I, i+1+2=i+3 by decide +kernel),
    (show ∀ i : I, i+1+1=i+2 by decide +kernel)] at h
  exact h
theorem between_other (p : Pt) (g : I) : leafR p g+dir g=leafL p g := by
  have h := opposite_dir (leafL p g) (g+3)
  rw [between_leaves,(show ∀ i : I, i+3+3=i by decide +kernel)] at h
  exact h

namespace Sector.Frame
variable {Y : Type} [Fintype Y] {Q : Sector Y} {p q : Pt} {g : I} {i j : Y}

theorem left (f : Q.Frame p g) : leafL p g ∈ Q.A := (true_bits ..).mp f.pattern.2.1
theorem right (f : Q.Frame p g) : leafR p g ∈ Q.A := (true_bits ..).mp f.pattern.2.2.1

theorem unique (f : Q.Frame p g) (m : q ∈ Q.A) (a : i ∈ Q.tags q) (b : j ∈ Q.tags q) :
    i=j := card_le_one.mp (Q.none_double f.single m) _ a _ b

theorem alone (f : Q.Frame p g) (m : q ∈ Q.A) (a : i ∈ Q.tags q) {r : Pt}
    (n : r ∈ Q.A) (b : i ∈ Q.tags r) : q=r :=
  card_le_one.mp (f.short i) _ (Q.tag_eq.mpr ⟨m,a⟩) _ (Q.tag_eq.mpr ⟨n,b⟩)

theorem skip_cell (f : Q.Frame p g) (q) (m : q ∈ Q.A) (a : i ∈ Q.tags q)
    (k : I) (b : q+dir k ∈ Q.A) : skip (ringBits (Q.T.set i) q) k=true := by
  exact adj_free (Q.apart i) k b (fun n =>
    Adj.ne ⟨k,rfl⟩ (f.alone m a b (Q.tag_eq.mp n).2))

theorem left_fold (f : Q.Frame p g) (a : i ∈ Q.tags (leafL p g)) :
    Fold (ringBits (Q.T.set i) (leafL p g)) g :=
  fold_of_skips ((Q.regular i).run f.left (Q.tag.mp a)).2.2
    (f.skip_cell _ f.left a _ (by rw [between_leaves]; exact f.right))
    (f.skip_cell _ f.left a _ (by rw [leaf_backL]; exact f.here))

theorem right_fold (f : Q.Frame p g) (a : i ∈ Q.tags (leafR p g)) :
    Fold (ringBits (Q.T.set i) (leafR p g)) (g+2) :=
  fold_of_skips ((Q.regular i).run f.right (Q.tag.mp a)).2.2
    (f.skip_cell _ f.right a _ (by
      rw [(show ∀ i : I, i+2+3=i+5 by decide +kernel),leaf_backR]; exact f.here))
    (f.skip_cell _ f.right a _ (by
      rw [(show ∀ i : I, i+2+4=i by decide +kernel),between_other]; exact f.left))

theorem left_hue (f : Q.Frame p g) (a : i ∈ Q.tags (leafL p g)) :
    Q.hue i=(!tint g) :=
  first_mark ((Q.regular i).pattern _ f.left) (f.left_fold a)
theorem right_hue (f : Q.Frame p g) (a : i ∈ Q.tags (leafR p g)) :
    Q.hue i=(!tint g) := by
  rw [first_mark ((Q.regular i).pattern _ f.right) (f.right_fold a),
    (show ∀ j : I, tint (j+2)=tint j by decide +kernel)]

theorem pair (f : Q.Frame p g) :
    ∃ i j, i ∈ Q.tags (leafL p g) ∧ j ∈ Q.tags (leafR p g) ∧ i ≠ j := by
  have a : leafL p g ∉ Q.core := by
    rw [f.center,mem_singleton]; exact (Adj.ne ⟨g+1,rfl⟩).symm
  have b : leafR p g ∉ Q.core := by
    rw [f.center,mem_singleton]; exact (Adj.ne ⟨g+2,rfl⟩).symm
  obtain ⟨i,u,_⟩ := Q.omitted f.left a
  obtain ⟨j,v,_⟩ := Q.omitted f.right b
  refine ⟨i,j,u,v,?_⟩
  rintro rfl
  exact Adj.ne ⟨g+3,between_leaves p g⟩ (f.alone f.left u f.right v)
end Sector.Frame
end Hex.Honey
