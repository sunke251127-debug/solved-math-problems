import ShapeBank
import Collision
import Mathlib.Data.List.Dedup

/-! Recover the classification at every fixed number of maximum independent
sets. The conclusions on a shelf use no claim of global coverage. -/
namespace Hex.Honey.Grow
open Finset Frontier

variable {T U : Shelf} {k n m t : ℕ} {A B : Finset Pt}

def slice (T : Shelf) (m : ℕ) := T.filter fun r => decide (Poly.total r.poly=m)
def kinds (T : Shelf) := (T.map Entry.poly).dedup
def leads (k : ℕ) (p : Poly) := (Poly.atD p k,Poly.atD p (k+1))
def ledger (T : Shelf) := (kinds T).map fun p => (Poly.total p,(slice T (Poly.total p)).length)

/-- The number of entries at each mass, and two ways to distinguish
the actual polynomials without reading all coefficients. -/
structure Summary (T : Shelf) (k n : ℕ) (rows : List (ℕ × ℕ)) : Prop where
  verified : Witnesses T k n
  totals : ((kinds T).map Poly.total).Nodup
  pairs : ((kinds T).map (leads k)).Nodup
  values : ledger T=rows

theorem Witnesses.sub (v : Witnesses T k n) (b : List.Sublist U T) (e : U.length=t) :
    Witnesses U k t :=
  ⟨e,fun a p => v.each a (b.subset p),(b.map Entry.key).nodup v.distinct⟩

theorem Witnesses.identifies (v : Witnesses T k n) :
    Within (stock T) A ↔ ∃! i : Fin T.length, Congruent (T.get i).cells.toFinset A := by
  constructor
  · rintro ⟨L,u,a⟩
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp y
    exact ⟨i,a,fun j h => v.sep j i (h.trans a.symm)⟩
  rintro ⟨i,h,_⟩
  exact ⟨_,List.mem_map_of_mem (List.get_mem _ i),h⟩

theorem Witnesses.matching (v : Witnesses T k n) (a : Within (stock T) A) :
    Optimal A k ∧ ∃ p ∈ kinds T, (maxima A).card=Poly.total p ∧
      (∀ j, frequency A j=Poly.atD p j) ∧ leadPair k A=leads k p := by
  obtain ⟨i,g,_⟩ := v.identifies.mp a
  obtain ⟨x,_,q⟩ := v.each _ (List.get_mem _ i)
  have f (j) := (g.frequencies j).trans (q.bins j)
  exact ⟨g.convey x,_,List.mem_dedup.mpr (List.mem_map_of_mem (List.get_mem T i)),
    g.max_count.trans q.count,f,Prod.ext (f _) (f _)⟩

theorem Witnesses.at_mass (v : Witnesses T k n) :
    Within (stock (slice T m)) A ↔ Within (stock T) A ∧ (maxima A).card=m := by
  constructor
  · rintro ⟨L,u,g⟩
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,b⟩ := List.mem_filter.mp y
    exact ⟨⟨_,List.mem_map_of_mem a,g⟩,g.max_count.trans
      ((v.each _ a).2.2.count.trans (of_decide_eq_true b))⟩
  rintro ⟨⟨L,u,g⟩,d⟩
  obtain ⟨r,y,rfl⟩ := List.mem_map.mp u
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨y,decide_eq_true
    ((v.each _ y).2.2.count.symm.trans (g.max_count.symm.trans d))⟩),g⟩

variable {rows : List (ℕ × ℕ)}

theorem Summary.size (v : Summary T k n rows) : (kinds T).length=rows.length :=
  by rw [← v.values,ledger,List.length_map]

theorem Summary.rigid (v : Summary T k n rows) (a : Within (stock T) A) (b : Within (stock T) B) :
    ((maxima A).card=(maxima B).card ↔ leadPair k A=leadPair k B) ∧
    (leadPair k A=leadPair k B ↔ ∀ j, frequency A j=frequency B j) := by
  obtain ⟨_,p,u,r,f,y⟩ := v.verified.matching a
  obtain ⟨_,q,w,s,g,z⟩ := v.verified.matching b
  have same (d : leadPair k A=leadPair k B) : p=q :=
    List.inj_on_of_nodup_map v.pairs u w (y.symm.trans (d.trans z))
  refine ⟨⟨fun e => ?_,fun e => r.trans ((congrArg Poly.total (same e)).trans s.symm)⟩,
    ⟨fun e j => ?_,fun h => Prod.ext (h _) (h _)⟩⟩
  · have E := List.inj_on_of_nodup_map v.totals u w (r.symm.trans (e.trans s))
    exact y.trans ((congrArg (leads k) E).trans z.symm)
  exact (f j).trans ((congrArg (fun l => Poly.atD l j) (same e)).trans (g j).symm)

theorem Summary.row (v : Summary T k n rows) (e : (m,t) ∈ rows) :
    Witnesses (slice T m) k t ∧
    (∀ A, Within (stock T) A ∧ (maxima A).card=m ↔
      ∃! i : Fin (slice T m).length, Congruent ((slice T m).get i).cells.toFinset A) := by
  rw [← v.values] at e
  obtain ⟨p,_,w⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
  have a := v.verified.sub (U:=slice T (Poly.total p)) List.filter_sublist rfl
  exact ⟨a,fun _ => v.verified.at_mass.symm.trans a.identifies⟩

theorem Summary.present (v : Summary T k n rows) (a : Within (stock T) A) :
    ∃ t, ((maxima A).card,t) ∈ rows := by
  obtain ⟨_,p,h,f,_⟩ := v.verified.matching a
  rw [f,← v.values]
  exact ⟨_,List.mem_map_of_mem h⟩

theorem Summary.global (v : Summary T k n rows) (c : ∀ A, Optimal A k → Within (stock T) A)
    (e : (m,t) ∈ rows) (d : ∀ w ∈ rows, m ≤ w.1) (p : 1 ≤ k) (q : 0 < t) :
    J k=m ∧ JointCatalogue (stock (slice T m)) k t := by
  have h := (v.row e).1
  have j : J k=m := by
    obtain ⟨A,x,y⟩ := J_spec p
    obtain ⟨b,l⟩ := v.present (c A x)
    let i : Fin (slice T m).length := ⟨0,by have := h.size; omega⟩
    have w := List.mem_filter.mp (List.get_mem (slice T m) i)
    have g := v.verified.each _ w.1
    exact le_antisymm ((J_le p g.1).trans (g.2.2.count.trans (of_decide_eq_true w.2)).le)
      ((d _ l).trans y.le)
  have u (A) : JointOptimal A k ↔ Within (stock (slice T m)) A := by
    rw [JointOptimal,j,v.verified.at_mass]
    exact and_congr_left fun _ => ⟨c _,fun a => (v.verified.matching a).1⟩
  refine ⟨j,by rw [stock,List.length_map,h.size],fun L w => (u _).mpr ⟨L,w,Congruent.refl _⟩,fun A => ?_⟩
  rw [u,h.identifies]
  let S := slice T m
  have b : (stock S).length=S.length := by rw [stock,List.length_map]
  constructor
  · rintro ⟨i,g,z⟩
    refine ⟨⟨i.val,b.symm ▸ i.isLt⟩,by simpa [stock] using g,fun j l => ?_⟩
    exact Fin.ext (congrArg (@Fin.val S.length) (z ⟨j.val,b ▸ j.isLt⟩ (by simpa [stock] using l)))
  rintro ⟨i,g,z⟩
  refine ⟨⟨i.val,b ▸ i.isLt⟩,by simpa [stock] using g,fun j l => ?_⟩
  exact Fin.ext (congrArg (@Fin.val (stock S).length) (z ⟨j.val,b.symm ▸ j.isLt⟩ (by simpa [stock] using l)))

end Hex.Honey.Grow
