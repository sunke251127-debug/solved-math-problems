import Moves
namespace Hex.Honey

structure Tile (h n m d k : ℕ) extends QuotientData h n m d where
  action : Moves m d k
  seed : Fin k → Fin m
  which : Fin m → Fin k
  via : Fin m → Fin d

namespace Tile
open Finset
variable {h n m d k : ℕ} (T : Tile h n m d k)
def gate (starts : Bool) (f : State) := starts=true → f (B 0)=true

def Forward (starts : Bool) := ∀ j : Fin m,
  j=T.seed (T.which j) ∨ (starts=true ∧ j=T.block (B 0)) ∨
    (T.links.src (T.via j) < j ∧ T.links.dst (T.via j)=j)

def cap (v : V) := T.block v=T.block (B 0)

def clear : Prop :=
  k ≤ T.action.slot (T.block (B 0)) ∧
  ∀ e, T.links.dst e ≠ T.block (B 0)

def matched (o : Pt) :=
  let a := T.index (B o)
  T.pt a true=o ∧ T.pt a false=o

def wall (o : Pt) :=
  T.cell (T.atTag o)=o ∧
  ∀ j, (T.cell j).1 ≤ o.1 ∧ ((T.cell j).1=o.1 → (T.cell j).2 ≤ o.2)
def inlet :=
  T.cell (T.atTag x)=x ∧
  ∀ j, 1 ≤ (T.cell j).1 ∧ ((T.cell j).1=1 → 0 ≤ (T.cell j).2)

structure Checked (starts : Bool) (o : Pt) : Prop where
  positive : 0<h
  shell : T.Correct
  order : T.Good
  vary : T.action.Verified T.links (T.block (B o))
  forward : T.Forward starts
  wall : T.wall o
  paired : T.matched o

variable {starts : Bool} {o : Pt}

theorem arrives (w : T.Forward starts) {g} (v : T.links.Valid g)
    (seeds : ∀ i, g (T.seed i)=true)
    (given : starts=true → g (T.block (B 0))=true) (i : Fin m) : g i=true := by
  rcases w i with a|⟨a,b⟩|⟨a,b⟩
  · rw [a];exact seeds _
  · rw [b];exact given a
  · have h := arrives w v seeds given (T.links.src (T.via i))
    exact b ▸ v (T.via i) h
termination_by i.val

theorem upper (w : T.Checked starts o) (mer : starts=true → T.matched 0) :
    Enough T.patch k (gate starts) := by
  let pin := fun i => T.representative (T.seed i)
  refine ⟨univ.image pin,card_image_le.trans_eq (card_univ.trans (Fintype.card_fin _)),?_,?_⟩
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (T.toQuotientData.rep w.order (T.seed j)).1
  intro f hf prior onpins v hv
  obtain ⟨g,valid,eq⟩ := T.toQuotientData.read w.order f hf
  rw [eq _ hv]
  apply T.arrives w.forward valid
  · intro i
    obtain ⟨u,r⟩ := T.toQuotientData.rep w.order (T.seed i)
    have e := eq _ u
    rw [r] at e
    exact e.symm.trans (onpins _ (mem_image_of_mem pin (mem_univ i)))
  · intro a
    have m : T.patch.M 0 0 := ⟨_,mer a⟩
    have b := black (T.toMesh.physical w.order.valid |>.adjacent _ _ m)
    exact (eq _ b).symm.trans (prior a)

theorem lower (w : T.Checked starts o) (L : V → Prop)
    (guard : ∀ v, L v → Live T.inside v ∧ k ≤ T.action.slot (T.block v)) :
    Required T.patch k o L := by
  intro f hf S sz
  obtain ⟨g,valid,eq⟩ := T.toQuotientData.read w.order _ hf
  obtain ⟨a,u,c,⟨j,e⟩,weak,still⟩ :=
    Moves.vary w.vary valid (S.image T.block) (card_image_le.trans_lt sz)
  refine ⟨_,T.toQuotientData.write w.order u,?_,?_,?_,?_⟩
  · intro v hv active
    exact (c _ (mem_image_of_mem _ hv)).trans (eq _ active).symm
  · obtain ⟨live,same⟩ := T.toQuotientData.rep w.order j
    refine ⟨_,live,?_⟩
    rw [Function.comp_apply,eq _ live,same]
    exact e
  · have m : T.patch.M o o := ⟨_,w.paired⟩
    have l := black ((T.toMesh.physical w.order.valid).adjacent _ _ m)
    rw [eq _ l]
    exact weak
  · intro v hv
    obtain ⟨l,u⟩ := guard _ hv
    exact (still _ u).trans (eq _ l).symm

theorem last (w : T.wall o) : lineEnd T.inside o := by
  refine ⟨⟨_,w.1⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact w.2 j

theorem base (w : T.Checked false 0) : Ready T.patch h k 0 := by
  have a := T.upper w (by simp)
  have eq : gate false = (fun _ => True) := by funext; simp [gate]
  rw [eq] at a
  exact ⟨T.toLayout.shell w.positive w.shell,T.toMesh.physical w.order.valid,a,
    T.lower w _ (fun _ h => h.elim),T.last w.wall,⟨_,w.paired⟩⟩
end Tile
end Hex.Honey
