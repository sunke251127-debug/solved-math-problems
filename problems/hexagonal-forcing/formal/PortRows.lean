import FullList
import GivenPins

/-! Derive the single and double port tables from the checked pin masks. -/
namespace Hex.Honey.Charge
open Finset Frontier
variable {h n m d : ℕ} {T : QuotientData h n m d} {R : Matrix m}
   {hop : Fin m → Fin m → Fin d} {L : List Tag} {i o : Pt}

def Tag.mode (x : Fin m) (t : Tag) :=
  if t.a.testBit x.val then Mode.high else
    if t.b.testBit x.val then Mode.free else Mode.blocked

theorem Tag.mode_val (x : Fin m) (t : Tag) : (mode x t).value=value m t.a x := by
  unfold mode value
  split_ifs <;> simp_all [Mode.value]

def Tag.stop (o : Fin m) (t : Tag) : EndRow :=
  ⟨mode o t,pop (omitMask t.b (2^o.val)) m⟩

def Tag.pass (i o : Fin m) (t : Tag) : BlockRow :=
  ⟨mode i t,mode o t,pop (omitMask t.b (2^i.val ||| 2^o.val)) m⟩

def Tag.checkOne (o : Fin m) (t : Tag) := (stop o t).total=pop t.b m

def Tag.checkTwo (i o : Fin m) (t : Tag) :=
  let r := pass i o t
  r.work+r.input.fee+r.out.fee=pop t.b m ∧
  r.work+r.out.fee=pop (omitMask t.b (2^i.val)) m ∧
  r.work+r.input.fee=pop (omitMask t.b (2^o.val)) m

instance (o : Fin m) (t : Tag) : Decidable (Tag.checkOne o t) := by
  unfold Tag.checkOne
  infer_instance

instance (i o : Fin m) (t : Tag) : Decidable (Tag.checkTwo i o t) := by
  unfold Tag.checkTwo
  infer_instance

theorem Tag.price {t : Tag} (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (s : t.safe R) {K : Finset V} (u : Active T.patch K)
    {w : ℕ} (f : K.image T.block=decode m w) :
    Fee T.patch (label T t) K (pop (omitMask t.b w) m) := by
  have g := quotient_price a b e u (Tag.order s)
  rw [Tag.pins_eq s e,f,← omit_bits,pop_decode] at g
  exact g

theorem Tag.base {t : Tag} (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (s : t.safe R) : Fee T.patch (label T t) ∅ (pop t.b m) := by
  have g := quotient_price a b e (K:=∅) (by simp [Active]) (Tag.order s)
  rw [Tag.pins_eq s e,image_empty,sdiff_empty,pop_decode] at g
  exact g

theorem Accurate.initial (l : Accurate R L)
    (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (v : Live T.inside (B o)) (z : ∀ t ∈ L, Tag.checkOne (T.block (B o)) t) :
    Record T.patch o L.toFinset (label T) (Tag.stop (T.block (B o))) := by
  refine ⟨l.lists a b,fun t _ => Tag.mode_val _ t,?_,?_⟩
  · intro t p
    have h := List.mem_toFinset.mp p
    have y := z t h
    unfold Tag.checkOne at y
    rw [y]
    exact Tag.base a b e (l.ok t h)
  intro t p
  exact Tag.price a b e (l.ok t (List.mem_toFinset.mp p))
    (by simpa [Active] using v) (w:=2^(T.block (B o)).val) (by simp)

theorem Accurate.extension (l : Accurate R L)
    (a : T.Good) (b : T.links.accounts R hop) (e : R.legal)
    (u : Live T.inside (B i)) (v : Live T.inside (B o))
    (z : ∀ t ∈ L, Tag.checkTwo (T.block (B i)) (T.block (B o)) t) :
    Transfer T.patch i o L.toFinset (label T) (Tag.pass (T.block (B i)) (T.block (B o))) := by
  refine ⟨l.lists a b,fun t _ => Tag.mode_val _ t,fun t _ => Tag.mode_val _ t,?_,?_,?_,?_⟩
  all_goals
    intro t p
    have h := List.mem_toFinset.mp p
    obtain ⟨e₁,e₂,e₃⟩ := z t h
  · rw [e₁]
    exact Tag.base a b e (l.ok t h)
  · rw [e₂]
    exact Tag.price a b e (l.ok t h) (by simpa [Active] using u) (by simp)
  · rw [e₃]
    exact Tag.price a b e (l.ok t h) (by simpa [Active] using v) (by simp)
  apply Tag.price a b e (l.ok t h) _ (w:=2^(T.block (B i)).val ||| 2^(T.block (B o)).val)
  · simp [union_bits]
  simp [Active,Mesh.patch,u,v]

end Hex.Honey.Charge
