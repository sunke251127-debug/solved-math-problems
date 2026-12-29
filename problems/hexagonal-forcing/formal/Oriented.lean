import PortRows

/-! The polarity at a cut changes between successive regions.
Store the active value of a source and the complemented value of a
sink. Equality across a join is unchanged because both sides apply
the same involution. -/
namespace Hex.Honey.Charge
open Finset
set_option autoImplicit false

def relabel (b x : Bool) := if b then !x else x

theorem relabel_eq {b x y : Bool} : relabel b x=relabel b y ↔ x=y := by
  cases b <;> simp [relabel]

structure Oriented (b : Bool) (P : Patch) (o : Pt) {α : Type} (S : Finset α)
    (f : α → State) (r : α → EndRow) : Prop extends Listing P S f where
  last : ∀ x ∈ S, (r x).side.value=relabel b (f x (B o))
  price : ∀ x ∈ S, Fee P (f x) ∅ (r x).total
  pending : ∀ x ∈ S, Fee P (f x) {B o} (r x).work

structure Biport (a b : Bool) (P : Patch) (i o : Pt) {α : Type} (S : Finset α)
    (f : α → State) (r : α → BlockRow) : Prop extends Listing P S f where
  start : ∀ x ∈ S, (r x).input.value=relabel a (f x (B i))
  last : ∀ x ∈ S, (r x).out.value=relabel b (f x (B o))
  full : ∀ x ∈ S, Fee P (f x) ∅ ((r x).work+(r x).input.fee+(r x).out.fee)
  left : ∀ x ∈ S, Fee P (f x) {B i} ((r x).work+(r x).out.fee)
  right : ∀ x ∈ S, Fee P (f x) {B o} ((r x).work+(r x).input.fee)
  both : ∀ x ∈ S, Fee P (f x) {B i,B o} (r x).work

variable {P Q : Patch} {α β : Type} {S : Finset α} {T : Finset β}
  {f : α → State} {g : β → State} {i o : Pt}
  {r : α → EndRow} {w : β → BlockRow}

variable {b₁ b₂ : Bool}

theorem Record.orient (l : Record P i S f r) : Oriented false P i S f r :=
  ⟨l.toListing,l.last,l.price,l.pending⟩

theorem Oriented.record (l : Oriented false P i S f r) : Record P i S f r :=
  ⟨l.toListing,l.last,l.price,l.pending⟩

theorem Oriented.join (l : Oriented b₁ P i S f r) (d : Biport b₁ b₂ Q i o T g w)
    (p : Perfect P) (q : Perfect Q) (z : Seam P Q i) (e : Q.M o o) :
    Oriented b₂ (paste P Q) o (pairs S T r w) (joined P f g) (pairedRows r w) := by
  have j (x y) : (x,y) ∈ pairs S T r w ↔ x ∈ S ∧ y ∈ T ∧ f x (B i)=g y (B i) := by
    rw [in_pairs]
    exact and_congr_right fun a => and_congr_right fun b => by rw [l.last x a,d.start y b,relabel_eq]
  have k := l.toListing.join d.toListing p q z j
  have h := black (q.adjacent _ _ e)
  refine ⟨k,?_,?_,?_⟩
  all_goals
    rintro ⟨x,y⟩ m
    obtain ⟨a,b,t⟩ := (j x y).mp m
    have rq : Same Q (joined P f g (x,y)) (g y) := splice_right z (l.legal x a) (d.legal y b) t
  · exact (d.last y b).trans (congrArg (relabel _) (rq _ h).symm)
  all_goals
    have lp : Same P (joined P f g (x,y)) (f x) := splice_left _ _ _
    have lp0 := (l.price x a).congr (by simp [Active]) lp
    have lp1 := (l.pending x a).congr (by simpa [Active] using black (p.adjacent _ _ z.mp)) lp
    have a1 := black (q.adjacent _ _ z.mq)
  · have r0 := (d.full y b).congr (by simp [Active]) rq
    have r1 := (d.left y b).congr (by simpa [Active] using a1) rq
    have v := seam_cost p q z (by simp [Active]) (k.legal _ m) lp0 lp1 r0 r1
    have u : (pairedRows r w (x,y)).total =
        min ((r x).total+((w y).work+(w y).out.fee))
          ((r x).work+((w y).work+(w y).input.fee+(w y).out.fee)) := by
      simp only [pairedRows,EndRow.total,EndRow.attach,BlockRow.charge]
      omega
    rw [u]
    exact v
  have r0 := (d.right y b).congr (by simpa [Active] using h) rq
  have r1 := (d.both y b).congr (by simp [Active,a1,h]) rq
  have v := seam_cost p q z (by simpa [Active] using h) (k.legal _ m) lp0 lp1 r0 r1
  have u : (pairedRows r w (x,y)).work =
      min ((r x).total+(w y).work) ((r x).work+((w y).work+(w y).input.fee)) := by
    simp only [pairedRows,EndRow.total,EndRow.attach,BlockRow.charge]
    omega
  rw [u]
  exact v

theorem Oriented.at_origin (l : Oriented b₁ P i S f r) :
    Oriented b₁ (relocate (-i) P) 0 S (slide (-i) f) r := by
  refine ⟨l.toListing.move _,?_,?_,?_⟩
  · intro x m
    rw [l.last x m]
    simp [slide,move,B]
  · intro x m
    simpa [slide] using (l.price x m).slide (-i)
  intro x m
  have z : move (-i) (B i)=B 0 := by simp [move,B]
  simpa only [slide,image_singleton,z] using (l.pending x m).slide (-i)

open Frontier
variable {h n m k : ℕ} {T₀ : QuotientData h n m k} {R : Matrix m}
   {hop : Fin m → Fin m → Fin k} {L : List Tag}

def Tag.polar (b : Bool) (x : Fin m) (t : Tag) :=
  if relabel b (t.a.testBit x.val) then Mode.high else
    if t.b.testBit x.val then Mode.free else Mode.blocked

theorem Tag.polar_val (b : Bool) (x : Fin m) (t : Tag) :
    (polar b x t).value=relabel b (value m t.a x) := by
  unfold polar value
  split_ifs <;> simp_all [Mode.value]

def Tag.cross (a b : Bool) (i o : Fin m) (t : Tag) : BlockRow :=
  ⟨polar a i t,polar b o t,pop (omitMask t.b (2^i.val ||| 2^o.val)) m⟩

def Tag.closed (a b : Bool) (i o : Fin m) (t : Tag) :=
  let r := cross a b i o t
  r.work+r.input.fee+r.out.fee=pop t.b m ∧
  r.work+r.out.fee=pop (omitMask t.b (2^i.val)) m ∧
  r.work+r.input.fee=pop (omitMask t.b (2^o.val)) m

instance (a b : Bool) (i o : Fin m) (t : Tag) : Decidable (Tag.closed a b i o t) := by
  unfold Tag.closed
  infer_instance

theorem Accurate.biport (l : Accurate R L)
    (a : T₀.Good) (b : T₀.links.accounts R hop) (e : R.legal)
    (u : Live T₀.inside (B i)) (v : Live T₀.inside (B o))
    (z : ∀ t ∈ L, Tag.closed b₁ b₂ (T₀.block (B i)) (T₀.block (B o)) t) :
    Biport b₁ b₂ T₀.patch i o L.toFinset (label T₀) (Tag.cross b₁ b₂ (T₀.block (B i)) (T₀.block (B o))) := by
  refine ⟨l.lists a b,fun t _ => Tag.polar_val _ _ t,fun t _ => Tag.polar_val _ _ t,?_,?_,?_,?_⟩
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
  apply Tag.price a b e (l.ok t h) _ (w:=2^(T₀.block (B i)).val ||| 2^(T₀.block (B o)).val)
  · simp [union_bits]
  simp [Active,Mesh.patch,u,v]

end Hex.Honey.Charge
