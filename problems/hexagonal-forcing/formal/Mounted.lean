import StepTile

/-! Open ends certified by a quotient together with two partial
distribution tables. The output is a source in both cases. -/
namespace Hex.Honey
open Finset Frontier

namespace QuotientData
variable {h n m d k : ℕ} (T : QuotientData h n m d)
  {R : Matrix m} {hop : Fin m → Fin m → Fin d}
  {U V' : List (Row m)} {L : List Pt} {o : Pt}

def entrance (T : QuotientData h n m d) :=
  (∃ i, T.cell i=x) ∧ ∀ j, 1 ≤ (T.cell j).1 ∧ ((T.cell j).1=1 → 0 ≤ (T.cell j).2)

theorem first_port (z : T.entrance) : lineStart T.inside 0 := by
  refine ⟨?_,?_⟩
  · rw [zero_add]; exact z.1
  rintro _ ⟨i,rfl⟩
  exact z.2 i

theorem initial_change (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (seen : Live T.inside (B o))
    (dst : simple R (T.block (B o)) true)
    (fst : Floor R (fullMask m) (fullMask m) k U=true)
    (snd : Floor R (absent (T.block (B o))) (absent (T.block (B o))) k V'=true) :
    Required T.patch k o (fun _ => False) := by
  intro f h S t
  obtain ⟨g,z,s⟩ := T.read a f h
  have l := (T.links.same_states R hop arcs g).mp z
  let u := T.block (B o)
  have v : (S.image T.block).card < k := card_image_le.trans_lt t
  have b : ∃ w, OrderStates R.rel w ∧ (∀ i ∈ S.image T.block, w i=g i) ∧
      (w u=true → g u=true) ∧ w ≠ g := by
    by_cases y : g u=true
    · obtain ⟨w,r,p,_,d⟩ := Frontier.alternative law fst l (by simp) v
      exact ⟨w,r,p,fun _ => y,d⟩
    have silent : ∀ i ∉ decode m (absent u), ∀ j, Frontier.dir R.rel i (g i) j → j=i := by
      intro i no
      have e : i=u := by simpa [absent,omit_bits] using no
      rw [e,Bool.eq_false_iff.mpr y]
      exact quiet law dst
    obtain ⟨w,r,p,o,d⟩ := Frontier.alternative law snd l silent v
    exact ⟨w,r,p,fun a => (o u (excludes u)).symm.trans a,d⟩
  obtain ⟨w,r,p,y,d⟩ := b
  refine ⟨w ∘ T.block,T.write a ((T.links.same_states R hop arcs w).mpr r),?_,?_,?_,
    fun _ n => n.elim⟩
  · exact fun v e m => (p _ (mem_image_of_mem _ e)).trans (s _ m).symm
  · by_contra! same
    apply d
    funext j
    obtain ⟨t,e⟩ := T.rep a j
    have q := (same _ t).trans (s _ t)
    rwa [Function.comp_apply,e] at q
  exact fun e => (s _ seen).trans (y e)

theorem begin_at (fit : T.Fit) (law : R.legal) (arcs : T.links.accounts R hop)
    (cells : T.lists L) (right : T.Exit 0) (pm : T.pairedAt 0)
    (dst : simple R (T.block (B 0)) true)
    (fst : Floor R (fullMask m) (fullMask m) k U=true)
    (snd : Floor R (absent (T.block (B 0))) (absent (T.block (B 0))) k V'=true) :
    ∃ P : Patch, P.C=areaOf L.toFinset ∧ FirstTile h k P 0 := by
  have m := T.toMesh.physical fit.good.valid
  exact ⟨T.patch,T.toLayout.exact_cells cells,T.toLayout.shell fit.positive fit.shell,m,
    T.initial_change fit.good law arcs (black (m.adjacent _ _ pm)) dst fst snd,
    Layout.exit_ok right,pm⟩

theorem extend_at (fit : T.Fit) (law : R.legal) (arcs : T.links.accounts R hop)
    (cells : T.lists L) (left : T.entrance) (right : T.Exit o)
    (pm : T.pairedAt 0) (last : T.pairedAt o) (x : 0 < o.1)
    (src : simple R (T.block (B 0)) true) (dst : simple R (T.block (B o)) true)
    (fst : Floor R (fullMask m) (absent (T.block (B 0))) k U=true)
    (snd : Floor R (absent (T.block (B o))) (neither (T.block (B 0)) (T.block (B o))) k V'=true) :
    ∃ (Q : Patch) (G : V → Prop), Q.C=areaOf L.toFinset ∧ StepTile h k Q G o := by
  have m := T.toMesh.physical fit.good.valid
  obtain ⟨y,w⟩ := T.bending fit.good law arcs (black (m.adjacent _ _ pm))
    (black (m.adjacent _ _ last)) src dst (fun _ => rfl) fst snd
  exact ⟨T.patch,_,T.toLayout.exact_cells cells,T.toLayout.shell fit.positive fit.shell,m,
    y,w,T.first_port left,Layout.exit_ok right,pm,last,x⟩
end QuotientData
end Hex.Honey