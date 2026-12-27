import RadixBill
import BillTables

/-! The packet polynomials on the two remaining sizes. Verification
is by radix counting, with an explicit strict bound on every digit. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
set_option autoImplicit false
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}
variable {a b : Strip Poly}

def tenP : Strip Poly := ⟨[0,0,0,0,0,30,62,34,2],[0,0,0,0,0,16,16],[0,0,0,0,16,16]⟩
def dozenP : Strip Poly := ⟨[0,0,0,0,0,0,62,126,66,2],[0,0,0,0,0,0,32,32],[0,0,0,0,0,32,32]⟩

def tenAtEnd : Strip Poly := ⟨[0,0,0,0,0,46,94,50,2],[0,0,0,0,0,16,16],[0,0,0,0,16,16]⟩
def dozenAtEnd : Strip Poly := ⟨[0,0,0,0,0,0,94,190,98,2],[0,0,0,0,0,0,32,32],[0,0,0,0,0,32,32]⟩

def pack (a b : Strip Poly) (e : Bool) : List Bill :=
  if e then packet off off 0 a.c ++ packet can can 1 a.s ++ packet lit lit 1 a.t
  else packet off off 0 b.c ++ packet off can 1 b.s ++ packet off lit 1 b.t ++
    packet can off 1 b.s ++ packet lit off 1 b.t

def records (L : List Tag) (P : List (Fin m × Bool)) (a b : Strip Poly) :=
  ∀ p ∈ P, ∀ q ∈ P, p=q ∨ p.2 ≠ q.2 →
    billCode (L.map (readBill p q))=billCode (pack a b (decide (p=q)))

def SmallPack (a b : Strip Poly) := ∀ e, (pack a b e).length<1024

set_option maxRecDepth 14000
theorem small_ten : SmallPack tenAtEnd tenP := by unfold SmallPack;decide +kernel
theorem small_dozen : SmallPack dozenAtEnd dozenP := by unfold SmallPack;decide +kernel

theorem Menu.from_code (h : Menu R n L P) (K : D.Key i R.rel c)
    (w : records L P a b) (l : L.length<1024) (e : SmallPack a b)
    (x : t ∈ D.joint i) (z : u ∈ D.joint i) (p : K.flag t ∈ P) (v : K.flag u ∈ P)
    (d : D.DistinctHues i) :
    D.Bills i t u (if t=u then blockEnd a else blockInside b) := by
  have m : K.flag t=K.flag u ↔ t=u :=
    ⟨fun y => K.flag_inj x z (congrArg Prod.fst y),congrArg _⟩
  have y : K.flag t=K.flag u ∨ (K.flag t).2 ≠ (K.flag u).2 :=
    or_iff_not_imp_left.mpr (fun h r => h (m.mpr (d _ x _ z (K.same_tint.mp r))))
  have f := w _ p _ v y
  have r := code_exact (L:=L.map (readBill (K.flag t) (K.flag u)))
    (by rw [List.length_map];exact l) (e (decide (K.flag t=K.flag u))) f
  intro F
  rw [h.bills K x z F,billsOf,bill_sum,(r.map F).sum_eq]
  simp only [m]
  by_cases q : t=u
  · rw [if_pos q,decide_eq_true q,blockEnd,bill_sum];rfl
  rw [if_neg q,decide_eq_false q,blockInside,bill_sum];rfl

def RateTest (B : List Pt) (n : ℕ) (a b : Strip Poly) :=
  ∀ {D : World} {i : D.Area} {k : ℕ}, 3≤k → Optimal D.A k → (n:ℤ) ≤ D.target i →
    Congruent B.toFinset (D.clip i) → D.DistinctHues i →
    ∀ t ∈ D.joint i, ∀ u ∈ D.joint i,
      D.Bills i t u (if t=u then blockEnd a else blockInside b)

theorem Verified.rates {B : List Pt} (h : Verified B R n L P)
    (w : records L P a b) (l : L.length<1024) (e : SmallPack a b) : RateTest B n a b := by
  rintro D i k hk g f ⟨c,F,y⟩ d t x u z
  obtain ⟨C⟩ := h.key
  obtain ⟨K⟩ := D.region_key (D.optimal_compact hk g i) C F y.symm
  exact h.from_code K w l e x z (h.flag K hk g f x) (h.flag K hk g f z) d

end Hex.Honey.Charge
