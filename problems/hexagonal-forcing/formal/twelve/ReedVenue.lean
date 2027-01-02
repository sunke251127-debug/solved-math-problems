import TrioLink
import ShoreSix
import PierCost

/-! An order-ten centre with either zero, one or two neutral contacts. The single number w records how many of the first contacts must have zero weight. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Charge Frontier
variable {S T W Z : Stock} {D₀ : List Pt} {m n w : ℕ} {R : Matrix m} {L : List Tag}
  {P : List (Fin m × Bool)} {U : List (Seat × Seat)} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat} {rev : Bool}

def Venue (S T Z : Stock) (n w : ℕ) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃j : D.Area⦄ ⦃t u : D.Gate⦄,
    Optimal D.A 10 → D.Rates j t u n w → D.TwoSides j t u S T →
    Congruent A.toFinset (D.clip j) → Within Z D.A

theorem venue_works (same : rev=true → S=T) (id : Identified D₀ R f)
    (check : Pruned R (depth n w) L P)
    (loc : ∀ w ∈ P, SeatsAt D₀ f [w] [pick w.1]) (screen : PairDesk D₀ rev n w L P pick U G)
    (use : ∀ p ∈ U, JoinsAt Z D₀ p.1 p.2 S T) : Venue S T Z n w D₀ := by
  intro E j t u a d s e
  obtain ⟨_,_,h⟩ := e
  exact E.pair_at (by decide) a d s same id check loc screen use h

theorem Venue.mono (a : Venue S T W n w D₀) (m : ∀ C ∈ W, C ∈ Z) : Venue S T Z n w D₀ := by
  intro E j t u q h v e
  obtain ⟨B,b,r⟩ := a E q h v e
  exact ⟨B,m B b,r⟩

variable {D : World} {i j r : D.Area} {t u : D.Gate} {c d b l : ℕ}
  {K : Ledger} {N : List ℕ} {s : Strip}

theorem direct (P : Numbering D N) (a : Optimal D.A 10) (h : stack K=actualBook P)
    (p : P.idx j=c) (q : P.idx i=d)
    (e : s ∈ K) (g : Books.Trio.Leaf s c b d) (v : degree d K=1) :
    ∃ t, stripKey s=record P t ∧ D.JoinAt j i t ∧ (b=1 → t ∈ D.zeroPorts j) := by
  obtain ⟨t,x,y,z,m⟩ := Books.Trio.edge_of P h p q e g.binary (List.mem_map.mpr ⟨_,g.parent,rfl⟩) g.tip
  have d : (D.joint i).card=1 := by rw [← degree_read P a h,q,v]
  refine ⟨t,x,⟨fun f => g.other (by rw [← q,f,p]),?_,y,m⟩,?_⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr z) (by rw [d,card_singleton])).symm
  intro r
  have o : (c,b) ∈ record P t := by rw [← x,stripKey,Multiset.mem_coe];exact g.parent
  obtain ⟨l,_,w⟩ := (record_mem P).mp o
  have f := P.inj ((congrArg Prod.fst w).trans p.symm)
  subst l
  have u : (D.debit j t).toNat=b := congrArg Prod.snd w
  exact mem_filter.mpr ⟨y,by unfold debit at u;omega⟩

theorem through (a : Optimal D.A 10) (e : D.Binary) (x : D.BentNine j t l)
    (y : D.JoinAt j i u) (ne : u≠t)
    (v : D.FaceSide j u S (D.wing j i u)) (z : D.FaceSide j t T x.path.cells)
    (g : (D.clip j).card+(D.clip i).card+(13+(D.clip x.tip).card)=H 10) :
    D.TwoSides j u t S T := by
  have p := x.leaf_clear e y ne
  refine ⟨_,_,?_,v,z,p⟩
  obtain ⟨o,h⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨r,k⟩ := x.path.sizes (by decide) a
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 o) r)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨x.path.clear e,p.disj⟩),
    card_union_of_disjoint (D.wing_disjoint y.sep y.near y.parent),k,h,g,a.2.2.2]

theorem full_face (a : Optimal D.A 10) (b : D.Binary) (x : D.BentNine j t 6) :
    D.FaceSide j t addW x.path.cells := by
  refine ⟨x.path.away b,fun _ _ _ e => ?_⟩
  exact x.path.in_frame b (D.trim_optimal (by decide) a t) e
    (x.path.represents (by decide) a (six_leaf D (by decide) a x.edge.own x.leaf)
      add6_checked spurW) addW_checked

end Books.Reed
end Hex.Honey
