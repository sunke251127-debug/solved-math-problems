import LinkOrder
import SoftSeam
import WeakGuard
/-! Translate a masked minimum certificate into two claims on
the actual vertex-labelled patch. -/
namespace Hex.Honey.QuotientData
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} (T : QuotientData h n m d) {i o : V} {c b : Bool}

def input (i : V) (v : V) : Prop := Live T.inside v ∧ T.block v=T.block i

theorem bending (a : T.Good) {R : Matrix m} (law : R.legal) {hop} (eq : T.links.accounts R hop)
    (seen : Live T.inside i) (last : Live T.inside o)
    (ext : simple R (T.block i) c) (out : simple R (T.block o) b)
    (sep : T.block o=T.block i → c=b)
    {X Y} (x : Floor R (fullMask m) (absent (T.block i)) k X=true)
    (y : Floor R (absent (T.block o)) (neither (T.block i) (T.block o)) k Y=true) :
    Flex T.patch k o b (T.input i) ∧ Release T.patch i o c b (T.input i) := by
  constructor
  · intro f h S t
    obtain ⟨g,z,s⟩ := T.read a f h
    have l := (T.links.same_states R hop eq g).mp z
    obtain ⟨u,w,fixed,r,p,diff⟩ :=
      weaken_at law out x y l (card_image_le (s:=S) (f:=T.block) |>.trans_lt t)
    refine ⟨u ∘ T.block,T.write a ((T.links.same_states R hop eq u).mpr w),?_,?_,?_,?_⟩
    · exact fun v e m => (fixed _ (mem_image_of_mem _ e)).trans (s _ m).symm
    · by_contra! same
      apply diff
      funext j
      obtain ⟨v,e⟩ := T.rep a j
      have q := (same _ v).trans (s _ v)
      rwa [Function.comp_apply,e] at q
    · exact fun e => (s _ last).trans (p e)
    rintro v ⟨v',t⟩
    rw [Function.comp_apply,s _ v',t,r]
  refine ⟨⟨seen,rfl⟩,?_⟩
  intro f h
  obtain ⟨g,z,s⟩ := T.read a f h
  let u := fun j => if j=T.block i then !c else g j
  have w : OrderStates R.rel u := relax law ext ((T.links.same_states R hop eq g).mp z)
  let t := fun v => if T.input i v then !c else f v
  have legal := T.write a ((T.links.same_states R hop eq u).mpr w)
  refine ⟨t,legal.eqOn (T.toMesh.physical a.valid) ?_,if_pos ⟨seen,rfl⟩,?_,
    fun _ e => if_neg e⟩
  · intro v a
    change Live T.inside v at a
    simp only [t,input,u,a,true_and,Function.comp_apply,s _ a]
  intro e
  by_cases q : T.input i o
  · have v := sep q.2
    rw [show t o=(!c) from if_pos q,v] at e
    cases b <;> contradiction
  exact (show t o=f o from if_neg q).symm.trans e

end Hex.Honey.QuotientData
