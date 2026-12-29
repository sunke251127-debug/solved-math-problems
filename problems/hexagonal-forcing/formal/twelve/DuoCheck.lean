import DuoFloor
import DuoArm

/-! Verification of the two costs using the order of a single arm. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k l a : ℕ} {L Z X : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i : Fin m} {S : Finset Pt}

theorem CenterTable.priced_at (z : T.CenterTable L R hop)
    (c : T.Socket S i) (o : simple R i false)
    (w : ∀ u : Fin m, u ∉ decode m a ↔ R.rel u i) {U V' : List (Row m)}
    (s : Floor R a a l U=true)
    (t : Floor R (absent i) (absent i) k V'=true)
    (f) (h : Legal T.patch f) : HeldAt T.patch (verts S) (price (verts S) true k l f) f := by
  intro P b
  obtain ⟨g,r,e⟩ := T.read z.good f h
  have y : (∀ v ∈ verts S, f v=true) ↔ g i=true := by
    constructor
    · intro m
      obtain ⟨v,p⟩ := T.rep z.good i
      exact (congrArg g p).symm.trans ((e _ v).symm.trans (m _ ((c.mark _ v).mpr p)))
    intro m v x
    rw [e v (c.sub _ x),(c.mark v (c.sub _ x)).mp x,m]
  have u : (P.image T.block).card < if g i then k else l := by
    apply card_image_le.trans_lt
    unfold price toll at b
    by_cases d : g i=true
    · rw [if_pos (y.mpr d)] at b
      simpa [d] using b
    rw [if_neg (mt y.mp d)] at b
    simpa [d] using b
  have v := (T.links.same_states R hop z.paths g).mp r
  obtain ⟨q,p,x,j,n⟩ := alternatives_at_sink z.law o w s t v u
  refine ⟨_,T.write z.good ((T.links.same_states R hop z.paths q).mpr p),
    fun v d m => (x _ (mem_image_of_mem _ d)).trans (e v m).symm,?_,?_⟩
  · obtain ⟨g,gap⟩ := Function.ne_iff.mp n
    obtain ⟨a,y⟩ := T.rep z.good g
    exact ⟨_,a,by rw [Function.comp_apply,e _ a,y];exact gap⟩
  intro v h
  rw [Function.comp_apply,e v (c.sub _ h),(c.mark _ (c.sub _ h)).mp h,j]

theorem CenterTable.priced_arm (z : T.CenterTable L R hop)
    (p : ∀ u ∈ basePair, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits basePair (corner u d) ↔ T.block (corner u d)=i)
    (o : simple R i false) (u : ∀ j : Fin m, j ∉ decode m a ↔ R.rel j i)
    (U V' : List (Row m)) (s : Floor R a a l U=true)
    (t : Floor R (absent i) (absent i) k V'=true)
    (e : L.toFinset=basePair.toFinset ∪ X.toFinset)
    (d : Disjoint basePair.toFinset X.toFinset) :
    PricedArm basePair.toFinset X.toFinset true k l := by
  let g : Seat := ((0,0),0)
  have q : Seat.cap g=basePair := by decide +kernel
  have r : T.Socket basePair.toFinset i := by
    rw [← q]
    exact T.socket_at z.layout (by decide +kernel) (by rw [q];exact p) (by rw [q];exact w)
  have f := z.flat
  have m := T.toLayout.exact_cells z.layout
  rw [e] at f m
  refine ⟨f,r.flat,d,?_,T.patch,m,T.toMesh.physical z.good.valid,
    T.socket_allows z.good z.law z.paths r o,?_,z.priced_at r o u s t⟩
  · obtain ⟨v,y⟩ := T.rep z.good i
    exact ⟨_,(r.mark _ v).mpr y⟩
  intro f h v p u b
  obtain ⟨g,_,t⟩ := T.read z.good f h
  rw [t _ (r.sub v p),t _ (r.sub u b),(r.mark _ (r.sub v p)).mp p,(r.mark _ (r.sub u b)).mp b]

end Hex.Honey.QuotientData
