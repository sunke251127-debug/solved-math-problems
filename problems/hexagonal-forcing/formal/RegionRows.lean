import RegionKey
import LocalTests
import Mass

/-! Partial assignments, padded with false off their support. This
normalisation counts each restriction once even at a shared terminal. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b : D.Block} {S T : Finset D.Area}

noncomputable def scope (S : Finset D.Area) := S.biUnion D.sites

theorem in_scope : b ∈ D.scope S ↔ ∃ i ∈ S, b ∈ D.sites i := mem_biUnion

noncomputable def forms (S : Finset D.Area) :=
  univ.filter fun s => (∀ i ∈ S, D.OnSites i s) ∧ ∀ b, b ∉ D.scope S → s b=false

theorem in_forms : s ∈ D.forms S ↔ (∀ i ∈ S, D.OnSites i s) ∧
    ∀ b, b ∉ D.scope S → s b=false := by simp only [forms,mem_filter,mem_univ,true_and]

noncomputable abbrev rows (i : D.Area) := D.forms {i}

theorem in_rows : s ∈ D.rows i ↔ D.OnSites i s ∧ ∀ b, b ∉ D.sites i → s b=false := by
  simp [rows,D.in_forms,scope]

theorem agree_forms (a : s ∈ D.forms S) (v : g ∈ D.forms S) (h : Agrees (D.scope S) s g) :
    s=g := by
  funext b
  by_cases m : b ∈ D.scope S
  · exact h _ m
  exact ((D.in_forms.mp a).2 _ m).trans ((D.in_forms.mp v).2 _ m).symm

theorem agree_rows (a : s ∈ D.rows i) (v : g ∈ D.rows i) (h : Agrees (D.sites i) s g) :
    s=g :=
  D.agree_forms a v (by simpa [scope])

theorem global_form [Nonempty D.Area] :
    s ∈ D.forms univ ↔ OrderStates D.le s := by
  rw [D.in_forms]
  constructor
  · intro a x y r
    refine D.by_steps (fun z => s z=true) ?_ r
    intro e h v
    change s (D.origin true e)=true at v
    change s (D.origin (!true) e)=true
    by_cases u : D.origin true e=D.origin (!true) e
    · rwa [← u]
    obtain ⟨j,l,d⟩ := D.cross_zone true h u
    exact a.1 j (mem_univ j) _ l _ d (D.order_edge h) v
  intro g
  refine ⟨fun _ _ u _ v _ => g u v,fun b n => ?_⟩
  obtain ⟨i,y⟩ := D.inside_some b
  exact (n (D.in_scope.mpr ⟨i,mem_univ i,y⟩)).elim

theorem global_mass [Nonempty D.Area] : (maxima D.A).card=(D.forms univ).card := by
  have m : maxima D.A=(D.forms univ).image D.coding.send := by
    ext X
    rw [in_maxima,mem_image]
    simp only [D.global_form]
    exact ⟨D.coding.decode,fun ⟨f,a,b⟩ => b ▸ D.coding.max_of a⟩
  rw [m,card_image_of_injective _ D.coding.inject]

def lit (t : D.Gate) (s : D.Block → Bool) := s t.val=D.hue t.val
noncomputable def hot (i : D.Area) (t : D.Gate) := (D.rows i).filter (D.lit t)
noncomputable def cold (i : D.Area) :=
  (D.rows i).filter fun s => ∀ t ∈ D.joint i, ¬D.lit t s

namespace Key
variable {D : World} {β : Type} {r : β → β → Prop} {c : Bool}
variable {i : D.Area} {t : D.Gate} (K : D.Key i r c) {f : β → Bool}

noncomputable def row (f : β → Bool) : D.Block → Bool :=
  fun b => if b ∈ D.sites i then recolour c (f (K.slot b)) else false

theorem here {b} (m : b ∈ D.sites i) : K.row f b=recolour c (f (K.slot b)) :=
  if_pos m

theorem row_lit (m : t ∈ D.joint i) : D.lit t (K.row f) ↔ Lit f (K.flag t) := by
  rw [lit,K.here ((D.near ..).mpr (D.at_joint.mp m).1)]
  change recolour c _=_ ↔ _=recolour c _
  exact (show ∀ x y z : Bool, recolour x y=z ↔ y=recolour x z by decide) _ _ _

theorem row_inj : Function.Injective K.row := by
  intro f g h
  funext b
  obtain ⟨x,n,rfl⟩ := K.onto b
  have y := congrFun h x
  rw [K.here n,K.here n,recolour_same] at y
  exact y

theorem row_ok (g : OrderStates r f) : K.row f ∈ D.rows i := by
  obtain ⟨s,a,d⟩ := K.fromLocal f g
  refine D.in_rows.mpr ⟨?_,fun _ n => if_neg n⟩
  intro b n u m
  rw [K.here n,K.here m,← d _ n,← d _ m]
  exact a _ _

theorem row_full {s} (a : s ∈ D.rows i) : ∃ f, OrderStates r f ∧ K.row f=s := by
  obtain ⟨g,w⟩ := D.variation s i
  obtain ⟨f,r,q⟩ := K.toLocal g (D.stay_order w (D.in_rows.mp a).1)
  refine ⟨_,r,D.agree_rows (K.row_ok r) a (fun b n => ?_)⟩
  rw [K.here n,← q _ n,w.1 _ n]

end Key
end Hex.Honey.World
