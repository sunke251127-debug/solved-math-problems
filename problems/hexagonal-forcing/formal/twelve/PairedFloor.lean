import TollFloor
import PortQueue

/-! Conditional certificates may suppress either colour of an open terminal. A certificate may also pay more than the requested lower bound. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

def lost (u b : Bool) := if u=b then 0 else 1

theorem Socket.bill (p : T.Socket A i) (a : T.Good) (b : Bool)
    (e : ∀ v, Live T.inside v → f v=g (T.block v)) :
    toll (verts A) b f=lost (g i) b := by
  have w : (∀ v ∈ verts A, f v=b) ↔ g i=b := by
    constructor
    · intro y
      obtain ⟨l,s⟩ := T.rep a i
      exact (congrArg g s).symm.trans ((e _ l).symm.trans (y _ ((p.mark _ l).mpr s)))
    intro t v u
    rw [e _ (p.sub _ u),(p.mark _ (p.sub _ u)).mp u,t]
  simp only [toll,lost,w]

def MixedFloors (R : Matrix m) (z : ℕ) (price : (Fin m → Bool) → ℕ) : Prop :=
  ∀ g, ∃ (a t : ℕ) (rows : List (Row m)),
    (∀ i ∉ decode m a, ∃ b, simple R i b ∧ g i=(!b)) ∧
    Floor R a z t rows=true ∧ price g≤t

theorem CenterTable.mixed (e : T.CenterTable L R hop) {W : Finset V}
    (live : ∀ v ∈ W, Live T.inside v) (cut : ∀ v ∈ W, T.block v ∉ decode m z)
    {fee : (Fin m → Bool) → ℕ} {target : State → ℕ}
    (p : MixedFloors R z fee)
    (eval : ∀ f (g : Fin m → Bool), (∀ v, Live T.inside v → f v=g (T.block v)) → target f=fee g)
    (f) (b : Legal T.patch f) : HeldAt T.patch W (target f) f := by
  intro P t
  obtain ⟨g,u,l⟩ := T.read e.good f b
  rw [eval f g l] at t
  obtain ⟨a,d,rows,q,s,bound⟩ := p g
  have w := (T.links.same_states R hop e.paths g).mp u
  have v : (P.image T.block).card < d := (card_image_le.trans_lt t).trans_le bound
  have silent : ∀ j ∉ decode m a, ∀ r, Frontier.dir R.rel j (g j) r → r=j := by
    intro j m
    obtain ⟨c,o,y⟩ := q j m
    rw [y]
    exact quiet e.law o
  obtain ⟨r,h,y,o,x⟩ := Frontier.alternative e.law s w silent v
  refine ⟨_,T.write e.good ((T.links.same_states R hop e.paths r).mpr h),
    fun v m i => (y _ (mem_image_of_mem _ m)).trans (l v i).symm,?_,?_⟩
  · obtain ⟨j,gap⟩ := Function.ne_iff.mp x
    obtain ⟨a,c⟩ := T.rep e.good j
    exact ⟨_,a,by rw [Function.comp_apply,l _ a,c];exact gap⟩
  intro v m
  exact (o _ (cut v m)).trans (l v (live v m)).symm

theorem three_pairs : ∀ a b c d e f : Bool,
    6-(lost a true+(lost b true+(lost c true+(lost d false+(lost e false+(lost f false+0)))))) ≤
      3+(a && !d).toNat+(b && !e).toNat+(c && !f).toNat := by decide +kernel

end Hex.Honey.QuotientData
