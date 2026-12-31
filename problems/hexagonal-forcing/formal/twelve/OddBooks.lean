import TenLabels
import PairParity

/-! The parity of each size-and-degree class constrains the location of a fixed region. This argument uses no enumeration of coordinates. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

def sheet (j : ℕ) : Frame := shelf[j-1]?.getD ([],[])

def oddAt (x : Frame) (v : ℕ × ℕ) := (decorated x.1 x.2 : Multiset (ℕ × ℕ)).count v%2=1

def clash (x : Frame) :=
  ∃ r ∈ decorated x.1 x.2, ∃ s ∈ decorated x.1 x.2, r≠s ∧ oddAt x r ∧ oddAt x s

theorem four_candidates (m : x ∈ shelf) :
    clash x ∨ x=sheet 4 ∨ x=sheet 6 ∨ x=sheet 30 ∨ x=sheet 32 := by
  revert x
  unfold clash oddAt
  decide +kernel

theorem central :
    oddAt (sheet 4) (20,2) ∧ oddAt (sheet 6) (10,2) ∧
    oddAt (sheet 30) (6,2) ∧ oddAt (sheet 32) (6,1) := by
  unfold oddAt
  decide +kernel

theorem odd_region (p : D.Wheel) {r : ℕ × ℕ}
    (h : Exhibits D.A x) (z : oddAt x r) :
    ∃ i, p.areaMap i=i ∧ dataAt D i=r := by
  by_contra! u
  have k := congrArg Prod.fst (key_read h.1 (h.2.2 D rfl))
  change (decorated x.1 x.2 : Multiset (ℕ × ℕ))=profiles D at k
  unfold oddAt at z
  rw [k,profiles,Multiset.count_map,← filter_val] at z
  have m : 2 ∣ (univ.filter (fun i => r=dataAt D i)).card := by
    apply paired_card p.area_action
    · intro i v
      refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v).2.trans ?_⟩
      rw [dataAt,dataAt,(place_degrees p.keep (p.area i)).2,p.area,
        card_image_of_injective _ p.g.chart.inj]
    intro i v t
    exact u i t (mem_filter.mp v).2.symm
  rw [← Finset.card_def] at z
  omega

def moving (p : D.Wheel) := p.g.mirror=true ∨ (!tint p.g.turn)=true

theorem no_clash {p : D.Wheel} (s : moving p) (h : Exhibits D.A x) : ¬clash x := by
  rintro ⟨r,_,t,_,n,w,l⟩
  obtain ⟨i,u,f⟩ := odd_region p h w
  obtain ⟨j,v,g⟩ := odd_region p h l
  have d : j=i := by
    rcases s with b|b
    · exact p.one_region (by decide) h.1 b u v
    exact p.unique b (by decide) h.1 u v
  subst j
  exact n (f.symm.trans g)

end Hex.Honey.Books
