import MaskReserve
import SievePorts

/-! A geometry certificate plus any collection of valid assignments.
Only witnesses of exclusions are needed. The number of assignments
of each induced order is established by a separate count DAG. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}


variable {A : List Pt} {H : List (CountRow m)} {W : Finset D.Gate}

structure Desk (A : List Pt) (R : Matrix m) (H : List (CountRow m)) : Prop where
  legal : R.legal
  key : Nonempty (Coding A.toFinset (Fin m) R.rel)
  counts : R.countTest H=true

variable {h p d : ℕ}

theorem deskCheck (T : QuotientData h p m d) (R : Matrix m)
    (hop : Fin m → Fin m → Fin d)
    (pos : 0 < h) (points : T.toLayout.lists A)
    (shell : T.Correct) (ok : T.Good) (law : R.legal) (paths : T.links.accounts R hop)
    (counted : R.countTest H=true) : Desk A R H := by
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
  exact ⟨law,⟨T.code ok disk eq law paths⟩,counted⟩

structure Sheet (R : Matrix m) (n : ℕ) (L : List Tag) (P : List (Fin m × Bool)) : Prop where
  legal : R.legal
  ok : ∀ v ∈ L, v.safe R
  outer : sweep R n L P

theorem Sheet.keep (a : Sheet R n L P) {p} (e : Eligible R.rel p n) : p ∈ P := by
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
  have b := a.ok _ h
  have q := e.2 _ (Tag.order b) g
  change n ≤ ((pins R.rel (value m v.a)).erase x).card at q
  rw [Tag.pins_eq b a.legal,card_erase_of_mem (at_bit.mpr y),pop_decode] at q
  have : 0 < pop v.b m := by
    rw [← pop_decode]
    exact card_pos.mpr ⟨x,at_bit.mpr y⟩
  omega

theorem Sheet.flag (a : Sheet R n L P) (K : D.Key i R.rel c) (hk : 3 ≤ k)
    (v : Optimal D.A k) (w : (n:ℤ) ≤ D.target i) (m : t ∈ D.joint i) : K.flag t ∈ P :=
  a.keep (K.eligible hk v m w)


def omitList : List (Fin m × Bool) → ℕ
  | [] => 0
  | p::Q => (2^p.1.val) ||| omitList Q

def slotMask (P : List (Fin m × Bool)) := omitMask (fullMask m) (omitList P)

theorem slot_members {x} : x ∈ decode m (slotMask P) ↔ ∀ p ∈ P, p.1 ≠ x := by
  have l : x ∈ decode m (omitList P) ↔ ∃ p ∈ P, p.1=x := by
    induction P with
    | nil => simp [omitList]
    | cons p P ih =>
      rw [omitList,union_bits,single_set,mem_union,mem_singleton,ih,eq_comm]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
  rw [slotMask,omit_bits,full_set,mem_sdiff,l]
  simp only [mem_univ,true_and,not_exists,not_and]

theorem Desk.guard (a : Desk A R H) (K : D.Key i R.rel c)
    (z : D.Separated) (s : W ⊆ D.joint i)
    (q : ∀ t ∈ W, K.flag t ∈ P) :
    Matrix.lookupMass H (slotMask P) ≤ (D.reserve i W).card := by
  rw [K.reserve_exact z s]
  apply (R.mass_le a.legal a.counts _).trans
  apply choices_mono (R.law a.legal)
  intro x e
  exact K.in_space.mpr fun t l => slot_members.mp e _ (q t l)

theorem Desk.measure (a : Desk A R H) (K : D.Key i R.rel c)
    (z : D.Separated) (s : W ⊆ D.joint i)
    (q : P.toFinset=W.image K.flag) {v : CountRow m}
    (b : v ∈ H) (e : v.free=slotMask P) :
    (D.reserve i W).card=v.total := by
  have y : decode m (slotMask P)=K.space W := by
    ext x
    rw [slot_members,K.in_space]
    constructor
    · intro h t j
      exact h _ (List.mem_toFinset.mp (q.symm ▸ mem_image_of_mem K.flag j))
    intro h p j
    obtain ⟨t,m,rfl⟩ := mem_image.mp (q ▸ List.mem_toFinset.mpr j)
    exact h t m
  rw [K.reserve_exact z s,← y,← e]
  exact R.count_sound a.legal a.counts _ b

end Hex.Honey.Charge
