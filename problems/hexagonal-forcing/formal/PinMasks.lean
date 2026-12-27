import MaskOrder

/-! Verify the pin mask of an entire local assignment directly from
the strict successor and predecessor masks of its order. -/
namespace Hex.Honey.Charge
open Finset Frontier
variable {m a b : ℕ} {i j : Fin m} {R : Matrix m}

def value (m a : ℕ) : Fin m → Bool := fun i => a.testBit i.val

theorem agree_mask (m a b : ℕ) :
    a &&& fullMask m=b &&& fullMask m ↔ value m a=value m b := by
  constructor
  · intro e
    funext i
    simpa [fullMask,i.isLt,value] using congrArg (fun u => Nat.testBit u i.val) e
  intro e
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases h : t < m
  · simpa [fullMask,h,value] using congrFun e ⟨t,h⟩
  simp [fullMask,h]

theorem clear (m a : ℕ) : a &&& fullMask m=0 ↔ ∀ j : Fin m, j ∉ decode m a := by
  rw [show (0:ℕ)=0 &&& fullMask m by simp,agree_mask]
  simp [funext_iff,value]

def blockers (R : Matrix m) (a : ℕ) (i : Fin m) : ℕ :=
  if value m a i then R.down i &&& a else omitMask (R.up i) a

theorem no_blocker (h : R.legal) :
    blockers R a i &&& fullMask m=0 ↔ essential R.rel (value m a) i := by
  rw [clear,blockers]
  by_cases t : value m a i=true
  · rw [if_pos t,inter_bits]
    constructor
    · intro n
      refine .inl ⟨t,?_⟩
      intro j a r
      rcases r with e|r
      · exact e
      apply False.elim
      apply n j
      exact mem_inter.mpr ⟨at_bit.mpr (((h.2 j i).1).symm.trans r),at_bit.mpr a⟩
    rintro (⟨_,v⟩|⟨q,_⟩)
    · intro j g
      obtain ⟨w,z⟩ := mem_inter.mp g
      have x : R.strict j i := (h.2 j i).1.trans (at_bit.mp w)
      exact R.strict_ne h x (v j (at_bit.mp z) (.inr x))
    simp [t] at q
  rw [if_neg t,omit_bits]
  constructor
  · intro n
    refine .inr ⟨by simp [t],?_⟩
    intro j a r
    rcases r with e|r
    · exact e.symm
    apply False.elim
    apply n j
    exact mem_sdiff.mpr ⟨at_bit.mpr r,fun y => by
      have k : value _ _ j=true := at_bit.mp y
      simp [k] at a⟩
  rintro (⟨u,_⟩|⟨_,v⟩)
  · exact (t u).elim
  intro j g
  obtain ⟨w,z⟩ := mem_sdiff.mp g
  have x : R.strict i j := at_bit.mp w
  have q : value m a j ≠ true := fun u => z (at_bit.mpr u)
  exact R.strict_ne h x (v j (by simp [q]) (.inr x)).symm

structure Tag where
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Tag.safe (R : Matrix m) (t : Tag) : Prop :=
  t.a &&& fullMask m=t.a ∧ ∀ i : Fin m,
    (value m t.a i=true → R.up i &&& t.a=R.up i) ∧
    (t.b.testBit i.val=true ↔ blockers R t.a i &&& fullMask m=0)

instance (R : Matrix m) (t : Tag) : Decidable (Tag.safe R t) := by unfold Tag.safe;infer_instance

theorem Tag.order {t : Tag} (s : t.safe R) : OrderStates R.rel (value m t.a) := by
  rintro i j (rfl|e) h
  · exact h
  exact at_bit.mp (le_bits m ((s.2 i).1 h) (at_bit.mpr e : j ∈ decode m (R.up i)))

theorem Tag.pins_eq {t : Tag} (s : t.safe R) (h : R.legal) :
    pins R.rel (value m t.a)=decode m t.b := by
  ext i
  rw [mem_pins,at_bit,(s.2 i).2,no_blocker h]

end Hex.Honey.Charge
