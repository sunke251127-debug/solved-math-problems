import NinthTariff
import NinthSides

/-! Two simultaneous marks on a central clip. Only counterexamples
to a proposed placement are needed for this part of the certificate. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {m n w k : ℕ} {A : List Pt} {S T Z : Stock} {c : Bool} {F : Chart c}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {B : List (Seat × Seat)} {G : List Pose} {f : V → Fin m} {pick : Fin m → Seat}
variable {rev : Bool}

namespace Charge

def depth (n w : ℕ) := if 1<w then 0 else n

structure Pruned (R : Matrix m) (n : ℕ) (L : List Tag) (P : List (Fin m × Bool)) : Prop where
  legal : R.legal
  rows : ∀ v ∈ L, v.safe R
  outer : sweep R n L P

theorem Pruned.keep (a : Pruned R n L P) {p} (e : Eligible R.rel p n) : p ∈ P := by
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
  have b := a.rows _ h
  have q := e.2 _ (Tag.order b) g
  change n ≤ ((pins R.rel (value m v.a)).erase x).card at q
  rw [Tag.pins_eq b a.legal,card_erase_of_mem (at_bit.mpr y),pop_decode] at q
  have : 0 < pop v.b m := by
    rw [← pop_decode]
    exact card_pos.mpr ⟨x,at_bit.mpr y⟩
  omega

def Routes (A : List Pt) (rev : Bool) (s t : Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∃ v ∈ B, ∃ g ∈ G, aligned A A g=true ∧
    ((markFit v.1 s g=true ∧ markFit v.2 t g=true) ∨
      (rev=true ∧ markFit v.1 t g=true ∧ markFit v.2 s g=true))

def PairDesk (A : List Pt) (rev : Bool) (n w : ℕ) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∀ x ∈ P, ∀ y ∈ P, Routes A rev (pick x.1) (pick y.1) B G ∨ ¬ Prices n w L x y

end Charge

namespace World
variable (D : World) {j : D.Area} {t u : D.Gate}

theorem pair_at (hk : 3≤k) (a : Optimal D.A k) (r : D.Rates j t u n w)
    (s : D.TwoSides j t u S T) (same : rev=true → S=T)
    (id : Identified A R f) (check : Pruned R (depth n w) L P)
    (loc : ∀ x ∈ P, SeatsAt A f [x] [pick x.1])
    (screen : PairDesk A rev n w L P pick B G)
    (use : ∀ p ∈ B, JoinsAt Z A p.1 p.2 S T) :
    ∀ ⦃c : Bool⦄ ⦃F : Chart c⦄, D.clip j=A.toFinset.image F.f → Within Z D.A := by
  intro c F e
  obtain ⟨C,rfl⟩ := id
  have o := D.optimal_compact hk a j
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  have z : (depth n w:ℤ) ≤ D.target j := by
    have := r.1
    unfold depth
    split <;> omega
  have m := check.keep (K.eligible hk a r.2.1 z)
  have p := check.keep (K.eligible hk a r.2.2.1 z)
  obtain ⟨_,w',ht⟩ := D.display_from_blocks o e.symm (loc _ m) l
    (List.mem_singleton_self _) r.2.1
  obtain ⟨_,p',hu⟩ := D.display_from_blocks o e.symm (loc _ p) l
    (List.mem_singleton_self _) r.2.2.1
  rw [List.mem_singleton] at w' p'
  rw [w'] at ht
  rw [p'] at hu
  obtain ⟨ab,mem,U,_,eq,alt⟩ := (screen _ m _ p).resolve_right
    (not_not.mpr (K.prices hk a r check.rows check.legal))
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have b := same_iff.mp eq
    rw [map_list] at b
    rw [e,← image_image,funext U.action,b]
  rcases alt with ⟨l,q⟩|⟨b,l,q⟩
  · exact s.locate im (D.show_move ht l) (D.show_move hu q) (use _ mem)
  obtain rfl := same b
  exact s.swap.locate im (D.show_move hu l) (D.show_move ht q) (use _ mem)

end World
end Hex.Honey
