import CrestMenu
import Tails2

/-! The internal six-port area of the 27-cell branch has two neutral contacts and a two-port leaf. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


def Grow.PortPairsSmall (A : List Pt) (B : List (Seat × Seat)) (S : Stock) : Prop :=
  ∀ x ∈ B, PathFringe A x.1 x.2 S add2 ∧ PathFringe A x.2 x.1 S add2

namespace World.FarLeg
variable (x : D.FarLeg j t) {B : List (Seat × Seat)} {G : List Pose}
    {A : List Pt} {S : Stock} {f : V → Fin m} {pick : Fin m → Seat}

def NeutralTwo : Prop :=
  D.target x.hub=2 ∧ (D.figures x.hub).q=6 ∧ (D.figures x.hub).D=0 ∧
    t ∈ D.zeroPorts x.hub ∧ x.post ∈ D.zeroPorts x.hub ∧ (D.figures x.tip).q=2

theorem read_short (a : Optimal D.A 10) (p : x.NeutralTwo)
    (e₀ : Congruent A.toFinset (D.clip x.hub))
    (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (screen : PairScreen A L P pick B G)
    (use : PortPairsSmall A B S) : x.Represents S := by
  obtain ⟨h,_,_,v,z,d⟩ := p
  obtain ⟨_,F,e⟩ := e₀
  obtain ⟨C,rfl⟩ := id
  have hk : 3≤10 := by decide
  have o := D.optimal_compact hk a x.hub
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  obtain ⟨m,n,q⟩ := check.toMenu.free_pair (n:=2) K hk a h.ge v z x.distinct
  obtain ⟨s,w,ht⟩ := D.display_from_blocks o e.symm (loc _ m) l (List.mem_singleton_self _) x.inner
  obtain ⟨r',r,hu⟩ := D.display_from_blocks o e.symm (loc _ n) l (List.mem_singleton_self _) x.edge.joint
  rw [List.mem_singleton] at w r
  subst s r'
  obtain ⟨ab,mem,U,_,eq,alt⟩ := (screen _ m _ n).resolve_right (not_not.mpr q)
  have im : D.clip x.hub=A.toFinset.image (F.comp U.chart).f := by
    change D.clip x.hub=A.toFinset.image (F.f ∘ U.chart.f)
    have w := same_iff.mp eq
    rw [map_list] at w
    rw [e,← image_image,funext U.action,w]
  have y := D.two_leaf (t:=x.post) hk a d
  rcases alt with ⟨w,p⟩|⟨w,p⟩
  · exact x.by_fringe hk a y add2_checked im (D.show_move ht w) (D.show_move hu p) (use _ mem).1
  exact x.by_fringe hk a y add2_checked im (D.show_move ht p) (D.show_move hu w) (use _ mem).2

theorem short_body (a : Optimal D.A 10) (p : x.NeutralTwo)
    (m0 : PortPairsSmall best3_0 PicksA.pairs S)
    (m1 : PortPairsSmall best3_1 PicksB.pairs S)
    (m2 : PortPairsSmall best3_2 PicksC.pairs S)
    (m3 : PortPairsSmall best3_3 PicksD.pairs S)
    (m4 : PortPairsSmall other3_0 PicksE.pairs S) : x.Represents S := by
  obtain ⟨_,q,d,_⟩ := id p
  obtain ⟨L,w,e⟩ := match_six (D.optimal_compact (by decide) a x.hub) q d
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact x.read_short a p e PicksA.identity_code Mid3A.checked PicksA.site PicksA.paired m0
  · exact x.read_short a p e PicksB.identity_code Mid3B.checked PicksB.site PicksB.paired m1
  · exact x.read_short a p e PicksC.identity_code Mid3C.checked PicksC.site PicksC.paired m2
  · exact x.read_short a p e PicksD.identity_code Mid3D.checked PicksD.site PicksD.paired m3
  · exact x.read_short a p e PicksE.identity_code Mid3E.checked PicksE.site PicksE.paired m4

end World.FarLeg

end Hex.Honey
