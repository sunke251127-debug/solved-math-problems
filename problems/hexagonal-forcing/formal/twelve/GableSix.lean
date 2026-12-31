import GableFringe
import FarMenu
import CrestPath

/-! At a three-way gate the middle region may have six ports. Only the two neutral contacts and the terminal arity are used by the pair screen. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace World.Spoke
variable (x : D.Spoke t i) {B : List (Seat × Seat)} {G : List Pose}
    {A : List Pt} {S : Stock} {f : V → Fin m} {pick : Fin m → Seat}

theorem gate (x : D.Spoke t i) (n : D.numRegion t=3) : t ∈ D.joint i :=
  D.at_joint.mpr ⟨x.inside,by omega⟩

def NeutralSix : Prop :=
  D.target i=2 ∧ (D.figures i).q=6 ∧ (D.figures i).D=0 ∧
    t ∈ D.zeroPorts i ∧ x.post ∈ D.zeroPorts i ∧ (D.figures x.tip).q=6

theorem read_neutral (w₀ : D.numRegion t=3) (a : Optimal D.A 10) (p : x.NeutralSix)
    (e₀ : Congruent A.toFinset (D.clip i))
    (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (screen : PairScreen A L P pick B G)
    (use : PortPairs A B S) : D.Drawn t i x.body S := by
  obtain ⟨h,_,_,v,z,d⟩ := p
  obtain ⟨_,F,e⟩ := e₀
  obtain ⟨C,rfl⟩ := id
  have hk : 3≤10 := by decide
  have o := D.optimal_compact hk a i
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  obtain ⟨m,n,q⟩ := check.toMenu.free_pair (n:=2) K hk a h.ge v z x.post_ne.symm
  obtain ⟨s,w,ht⟩ := D.display_from_blocks o e.symm (loc _ m) l (List.mem_singleton_self _) (x.gate w₀)
  obtain ⟨r',r,hu⟩ := D.display_from_blocks o e.symm (loc _ n) l (List.mem_singleton_self _) x.edge.joint
  rw [List.mem_singleton] at w r
  subst s r'
  obtain ⟨ab,mem,U,_,eq,alt⟩ := (screen _ m _ n).resolve_right (not_not.mpr q)
  have im : D.clip i=A.toFinset.image (F.comp U.chart).f := by
    change D.clip i=A.toFinset.image (F.f ∘ U.chart.f)
    have w := same_iff.mp eq
    rw [map_list] at w
    rw [e,← image_image,funext U.action,w]
  have y := six_leaf D hk a x.edge.own d
  rcases alt with ⟨w,p⟩|⟨w,p⟩
  · exact x.by_fringe hk a y add6_checked im (D.show_move ht w) (D.show_move hu p) (use _ mem).1
  exact x.by_fringe hk a y add6_checked im (D.show_move ht p) (D.show_move hu w) (use _ mem).2

theorem neutral_body (w₀ : D.numRegion t=3) (a : Optimal D.A 10) (p : x.NeutralSix)
    (m0 : PortPairs best3_0 PicksA.pairs S)
    (m1 : PortPairs best3_1 PicksB.pairs S)
    (m2 : PortPairs best3_2 PicksC.pairs S)
    (m3 : PortPairs best3_3 PicksD.pairs S)
    (m4 : PortPairs other3_0 PicksE.pairs S) : D.Drawn t i x.body S := by
  obtain ⟨_,q,d,_⟩ := id p
  obtain ⟨L,w,e⟩ := match_six (D.optimal_compact (by decide) a i) q d
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact x.read_neutral w₀ a p e PicksA.identity_code Mid3A.checked PicksA.site PicksA.paired m0
  · exact x.read_neutral w₀ a p e PicksB.identity_code Mid3B.checked PicksB.site PicksB.paired m1
  · exact x.read_neutral w₀ a p e PicksC.identity_code Mid3C.checked PicksC.site PicksC.paired m2
  · exact x.read_neutral w₀ a p e PicksD.identity_code Mid3D.checked PicksD.site PicksD.paired m3
  · exact x.read_neutral w₀ a p e PicksE.identity_code Mid3E.checked PicksE.site PicksE.paired m4

end World.Spoke

end Hex.Honey
