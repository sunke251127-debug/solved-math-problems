import PayBranch

/-! Select a conditional lower-bound certificate using only the bits
of the open terminals. The held variables need not all be quiet. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

def debit (b : Bool) : ℕ := if b then 0 else 1

theorem Socket.charge (p : T.Socket A i) (a : T.Good)
    (e : ∀ v, Live T.inside v → f v=g (T.block v)) :
    toll (verts A) true f=debit (g i) := by
  have w : (∀ v ∈ verts A, f v=true) ↔ g i=true := by
    constructor
    · intro y
      obtain ⟨l,s⟩ := T.rep a i
      exact (congrArg g s).symm.trans ((e _ l).symm.trans (y _ ((p.mark _ l).mpr s)))
    intro t v u
    rw [e _ (p.sub _ u),(p.mark _ (p.sub _ u)).mp u,t]
  simp only [toll,debit,w]

def Discounts (R : Matrix m) (z : ℕ) (price : (Fin m → Bool) → ℕ) : Prop :=
  ∀ g, ∃ (a : ℕ) (rows : List (Row m)),
    (∀ i ∉ decode m a, simple R i false ∧ g i=true) ∧ Floor R a z (price g) rows=true

theorem CenterTable.discount (e : T.CenterTable L R hop) {W : Finset V}
    (live : ∀ v ∈ W, Live T.inside v) (cut : ∀ v ∈ W, T.block v ∉ decode m z)
    {fee : (Fin m → Bool) → ℕ} {target : State → ℕ}
    (p : Discounts R z fee)
    (eval : ∀ f (g : Fin m → Bool), (∀ v, Live T.inside v → f v=g (T.block v)) → target f=fee g)
    (f) (b : Legal T.patch f) : HeldAt T.patch W (target f) f := by
  intro P t
  obtain ⟨g,u,l⟩ := T.read e.good f b
  rw [eval f g l] at t
  obtain ⟨a,rows,q,s⟩ := p g
  have w := (T.links.same_states R hop e.paths g).mp u
  have v : (P.image T.block).card < fee g := card_image_le.trans_lt t
  have silent : ∀ j ∉ decode m a, ∀ r, Frontier.dir R.rel j (g j) r → r=j := by
    intro j m
    rw [(q j m).2]
    exact quiet e.law (q j m).1
  obtain ⟨r,h,y,o,x⟩ := Frontier.alternative e.law s w silent v
  refine ⟨_,T.write e.good ((T.links.same_states R hop e.paths r).mpr h),
    fun v m i => (y _ (mem_image_of_mem _ m)).trans (l v i).symm,?_,?_⟩
  · obtain ⟨j,gap⟩ := Function.ne_iff.mp x
    obtain ⟨a,c⟩ := T.rep e.good j
    exact ⟨_,a,by rw [Function.comp_apply,l _ a,c];exact gap⟩
  intro v m
  exact (o _ (cut v m)).trans (l v (live v m)).symm

end Hex.Honey.QuotientData
