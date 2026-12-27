import RegionRows
import FullList
import SpectrumCheck

/-! The order and an exhaustive list of its assignments certify which
ends remain candidates for sharing. A discarded extremal coordinate
has a witness with fewer than n other pins on its inactive side. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

def sweep (R : Matrix m) (n : ℕ) (L : List Tag) (P : List (Fin m × Bool)) :=
  ∀ x : Fin m, ∀ d : Bool, (∀ j : Fin m, (R.side x (!d)).testBit j.val=false) →
    (x,d) ∈ P ∨ ∃ v ∈ L, v.a.testBit x.val ≠ d ∧ v.b.testBit x.val=true ∧ pop v.b m ≤ n

structure Menu (R : Matrix m) (n : ℕ) (L : List Tag) (P : List (Fin m × Bool)) : Prop where
  legal : R.legal
  rows : Accurate R L
  outer : sweep R n L P

theorem Menu.keep (a : Menu R n L P) {p} (e : Eligible R.rel p n) : p ∈ P := by
  obtain ⟨x,d⟩ := p
  have z : ∀ j : Fin m, (R.side x (!d)).testBit j.val=false := by
    intro j
    apply Bool.eq_false_iff.mpr
    intro u
    cases d
    · have b : R.strict x j := u
      exact R.strict_ne a.legal b (e.1 j (.inr b)).symm
    have b : R.strict j x := (a.legal.2 j x).1.trans u
    exact R.strict_ne a.legal b (e.1 j (.inr b))
  refine (a.outer x d z).resolve_right ?_
  rintro ⟨v,h,g,y,w⟩
  have b := a.rows.ok _ h
  have q := e.2 _ (Tag.order b) g
  change n ≤ ((pins R.rel (value m v.a)).erase x).card at q
  rw [Tag.pins_eq b a.legal,card_erase_of_mem (at_bit.mpr y),pop_decode] at q
  have : 0 < pop v.b m := by
    rw [← pop_decode]
    exact card_pos.mpr ⟨x,at_bit.mpr y⟩
  omega

theorem Menu.flag (a : Menu R n L P) (K : D.Key i R.rel c) (hk : 3 ≤ k)
    (v : Optimal D.A k) (w : (n:ℤ) ≤ D.target i) (m : t ∈ D.joint i) : K.flag t ∈ P :=
  a.keep (K.eligible hk v m w)

variable {h p d : ℕ} {A : List Pt} {T : QuotientData h p m d}
  {hop : Fin m → Fin m → Fin d} {poly : Poly} {rows : List (Row m)}

structure Verified (A : List Pt) (R : Matrix m) (n : ℕ) (L : List Tag)
    (P : List (Fin m × Bool)) : Prop extends Menu R n L P where
  key : Nonempty (Coding A.toFinset (Fin m) R.rel)

theorem verify (T : QuotientData h p m d) (R : Matrix m)
    (hop : Fin m → Fin m → Fin d) (poly : Poly) (rows : List (Row m))
    (pos : 0 < h) (points : T.toLayout.lists A)
    (shell : T.Correct) (ok : T.Good) (law : R.legal) (paths : T.links.accounts R hop)
    (cert : R.certify poly rows=true) (safe : ∀ t ∈ L, t.safe R)
    (diff : (L.map Tag.a).Nodup) (len : L.length=Poly.total poly)
    (keep : sweep R n L P) : Verified A R n L P := by
  have disk := T.toLayout.shell pos shell
  obtain ⟨B,z,eq,_⟩ := disk.flat
  have e : B=A.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x a
      have b : T.inside x := by rw [eq];exact a
      obtain ⟨i,rfl⟩ := b
      exact List.mem_toFinset.mpr (List.mem_of_getElem? (points.2 i))
    exact (List.toFinset_card_le (l:=A)).trans (points.1.trans z.symm).le
  subst B
  exact ⟨⟨law,certify_list law cert safe diff len,keep⟩,⟨T.code ok disk eq law paths⟩⟩

end Hex.Honey.Charge
