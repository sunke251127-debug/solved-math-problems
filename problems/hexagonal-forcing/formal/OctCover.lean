import OctStructure
import Group8

/-! The six labelled sublists cover any optimal system in the plane.
The label records the hub case or the middle clip up to congruence. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Grow

inductive OctLabel where
  | hub | a | b | c | d | e
  deriving DecidableEq

def OctLabel.stock : OctLabel → Stock
  | .hub => octH
  | .a => octA
  | .b => octB
  | .c => octC
  | .d => octD
  | .e => octE

theorem OctLabel.in_list {A : Finset Pt} (v : OctLabel) (x : Within v.stock A) :
    Within octAll A := by
  have p : Within octH A ∨ Within octMiddle A := by
    cases v
    · exact .inl x
    · exact .inr (octA_in x)
    · exact .inr (octB_in x)
    · exact .inr (octC_in x)
    · exact .inr (octD_in x)
    · exact .inr (octE_in x)
  rcases p with ⟨B,m,y⟩|⟨B,m,y⟩
  · exact ⟨B,List.mem_append.mpr (.inl m),y⟩
  exact ⟨B,List.mem_append.mpr (.inr m),y⟩

end Grow

namespace World
variable (D : World) {r : D.Area}

def OctKind (r : D.Area) : OctLabel → Prop
  | .hub => (D.figures r).q=8
  | .a => (D.figures r).q=6 ∧ Congruent best3_0.toFinset (D.clip r)
  | .b => (D.figures r).q=6 ∧ Congruent best3_1.toFinset (D.clip r)
  | .c => (D.figures r).q=6 ∧ Congruent best3_2.toFinset (D.clip r)
  | .d => (D.figures r).q=6 ∧ Congruent best3_3.toFinset (D.clip r)
  | .e => (D.figures r).q=6 ∧ Congruent other3_0.toFinset (D.clip r)

theorem oct_kind (a : Optimal D.A 8) (g : D.gap r=1) : ∃ v, D.OctKind r v := by
  obtain ⟨_,_,d,f⟩ := D.order_eight a g
  rcases f with ⟨q,_⟩|⟨q,_⟩
  · exact ⟨.hub,q⟩
  obtain ⟨L,w,e⟩ := match_six (D.optimal_compact (by decide) a r) q d
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.a,q,e⟩
  · exact ⟨.b,q,e⟩
  · exact ⟨.c,q,e⟩
  · exact ⟨.d,q,e⟩
  · exact ⟨.e,q,e⟩

theorem oct_stock (a : Optimal D.A 8) (g : D.gap r=1) (v : OctLabel) (p : D.OctKind r v) :
    Within v.stock D.A := by
  cases v
  · exact D.eight_hub a g p
  · exact D.triple_cover a g p.1 p.2 PicksA.identity_code Mid3A.checked
      PicksA.site PicksA.paired octA_joins
  · exact D.triple_cover a g p.1 p.2 PicksB.identity_code Mid3B.checked
      PicksB.site PicksB.paired octB_joins
  · exact D.triple_cover a g p.1 p.2 PicksC.identity_code Mid3C.checked
      PicksC.site PicksC.paired octC_joins
  · exact D.triple_cover a g p.1 p.2 PicksD.identity_code Mid3D.checked
      PicksD.site PicksD.paired octD_joins
  · exact D.triple_cover a g p.1 p.2 PicksE.identity_code Mid3E.checked
      PicksE.site PicksE.paired octE_joins

end World

theorem Grow.cover8 (A : Finset Pt) (a : Optimal A 8) : Within octAll A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=1) a
  obtain ⟨v,p⟩ := D.oct_kind a g
  exact v.in_list (D.oct_stock a g v p)

end Hex.Honey
