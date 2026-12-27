import PanelPorts
import SpectrumCheck

/-! A certified histogram on a listed patch can also serve as a
construction with a prescribed open end and two distinct centres. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

theorem World.finite_need (D : World) : Need D.patch (forcing D.A) := by
  intro f g S w
  obtain ⟨t,y⟩ := D.read g
  have no : ¬ Identifies (OrderStates D.le) (f ∘ D.rep) (S.image D.lab) := by
    intro h
    exact (D.firm (witness_iff D.A) _ t _ h).not_gt (card_image_le.trans_lt w)
  unfold Identifies at no
  push Not at no
  obtain ⟨r,e,h,z⟩ := no
  refine ⟨_,D.write e,?_,?_⟩
  · intro v a x
    exact (h _ (mem_image_of_mem _ a)).symm.trans (y v (D.live_iff.mp x))
  obtain ⟨b,s⟩ := Function.ne_iff.mp z
  exact ⟨D.rep b,D.live_iff.mpr (D.rep_active b),by
    rw [Function.comp_apply,D.rep_lab]
    exact s⟩

theorem Layout.exact_cells {L : List Pt} (T : Layout h) (e : T.lists L) :
    T.inside=areaOf L.toFinset := by
  funext p
  apply propext
  change (∃ i, T.cell i=p) ↔ p ∈ L.toFinset
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_of_getElem? (e.2 i)
  intro m
  obtain ⟨j,t,rfl⟩ := List.mem_iff_getElem.mp m
  refine ⟨⟨j,e.1 ▸ t⟩,?_⟩
  have r : L[j]?=some (T.cell ⟨j,e.1 ▸ t⟩) := e.2 ⟨j,e.1 ▸ t⟩
  exact (Option.some.inj (r.symm.trans (List.getElem?_eq_getElem t)))

theorem QuotientData.two_centres {m d : ℕ} (T : QuotientData h n m d)
    {p q : Pt} (x : T.includes p) (y : T.includes q) (z : p ≠ q) :
    Centers T.inside 2 := by
  refine ⟨{p,q},by simp [z],?_⟩
  intro r h
  rcases mem_insert.mp h with rfl|a
  · exact x
  rw [mem_singleton.mp a]
  exact y

theorem QuotientData.cap_cert {m d : ℕ} (T : QuotientData h n m d)
    {L : List Pt} {p : Frontier.Poly} (fit : T.Fit) (eq : T.lists L) (r : Report L h p)
    (a : Frontier.Poly.first p=k) (x : Centers T.inside 2)
    (w : T.Exit u) (l : T.pairedAt u) : EndPatch T.patch h k 2 u := by
  have pm := T.toMesh.physical fit.good.valid
  refine ⟨(T.toLayout.shell fit.positive fit.shell).flat,pm,x,?_,Layout.exit_ok w,l⟩
  let D : World := ⟨L.toFinset,T.patch.M,flat_iff_holeFree.mpr r.valid,by
    change Perfect ⟨areaOf L.toFinset,T.patch.M⟩
    rw [← show T.patch.C=areaOf L.toFinset from T.toLayout.exact_cells eq]
    exact pm⟩
  have e : T.patch=D.patch := by
    have f : T.patch.C=D.patch.C := T.toLayout.exact_cells eq
    exact congrArg (fun y => Patch.mk y T.patch.M) f
  rw [e,← a,← r.value]
  exact D.finite_need

end Hex.Honey
