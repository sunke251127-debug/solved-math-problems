import SkeletonGraph
import EstuaryTransfer

/-! Forgetting the signs and the terminal names is well defined. The labelled vertex set alone determines the order. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


theorem ordered (hk : 3≤k) (a : Optimal D.A k) :
    (∑ i : D.Area, ports i.val.card)+1=2*k+Fintype.card D.Area := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have u := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have r (i) := (labels D hk a i).2.1
  simp_rw [r]
  rw [D.total_ends,u]

theorem equal_order (hk : 3≤k) (a : Optimal D.A k) (hn : 3≤n) (b : Optimal E.A n)
    (F : D.Area ≃ E.Area) (v : ∀ i, i.val.card=(F i).val.card) : k=n := by
  have c : (∑ i : D.Area, ports i.val.card)=∑ j : E.Area, ports j.val.card := by
    simpa only [← v] using F.sum_comp (fun j => ports j.val.card)
  have u := ordered hk a
  rw [Fintype.card_congr F,c,ordered hn b] at u
  omega

theorem pairing (P : Numbering D w) (Q : Numbering E w) :
    ∃ F : D.Area ≃ E.Area, ∀ i, Q.idx (F i)=P.idx i := by
  choose f g using fun i => Q.full _ (P.loc i)
  have h : Function.Bijective f := by
    refine ⟨fun i j e => P.inj (by rw [← g,← g j,e]),?_⟩
    intro j
    obtain ⟨i,p⟩ := P.full _ (Q.loc j)
    exact ⟨i,Q.inj ((g i).trans p)⟩
  exact ⟨Equiv.ofBijective _ h,g⟩

theorem recorded (P : Numbering D w) (Q : Numbering E w)
    (b : actualBook P=actualBook Q) (e : t ∈ both D) :
    ∃ u ∈ both E, record P t=record Q u := by
  have q : record P t ∈ actualBook Q := by
    rw [← b]
    exact Multiset.mem_map.mpr ⟨t,e,rfl⟩
  obtain ⟨u,l,r⟩ := Multiset.mem_map.mp q
  exact ⟨u,l,r.symm⟩

theorem follows (hk : 3≤k) (a : Optimal D.A k) (P : Numbering D w)
    (Q : Numbering E w) (e : actualBook P=actualBook Q) (F : D.Area ≃ E.Area)
    (v : ∀ i, Q.idx (F i)=P.idx i) (g : near D i j) : near E (F i) (F j) := by
  obtain ⟨d,t,x,y⟩ := g
  obtain ⟨u,_,b⟩ := recorded P Q e (is_shared hk a x y d)
  have r {z} (h : z ∈ D.adjacentAreas t) : F z ∈ E.adjacentAreas u := by
    have p : (P.idx z,(D.debit z t).toNat) ∈ record Q u := by
      rw [← b]
      exact (record_mem P).mpr ⟨z,h,rfl⟩
    obtain ⟨l,m,c⟩ := (record_mem Q).mp p
    have q : Q.idx l=P.idx z := congrArg Prod.fst c
    rwa [← Q.inj (q.trans (v z).symm)]
  exact ⟨F.injective.ne d,u,r x,r y⟩

theorem forget (hk : 3≤k) (a : Optimal D.A k) (hn : 3≤n) (b : Optimal E.A n)
    (c : CommonTree D E) : Nonempty (Iso D E) := by
  obtain ⟨w,P,Q,e⟩ := c
  obtain ⟨F,v⟩ := pairing P Q
  refine ⟨F,fun i => by rw [← P.cell,← Q.cell,v],fun i j => ?_⟩
  refine ⟨follows hk a P Q e F v,fun m => ?_⟩
  have r (j) : P.idx (F.symm j)=Q.idx j := by rw [← v,F.apply_symm_apply]
  simpa using follows hn b Q P e.symm F.symm r m

theorem same_order (hk : 3≤k) (a : Optimal D.A k) (hn : 3≤n) (b : Optimal E.A n)
    (c : CommonTree D E) : k=n := by
  obtain ⟨s⟩ := forget hk a hn b c
  exact equal_order hk a hn b s.f s.cells

end Skeleton

end Hex.Honey.Books
