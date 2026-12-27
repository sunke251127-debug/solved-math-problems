import EquiPatch

/-! Additional information used to rule out reversal. In the
zero-residue family the columns of height one are the markers. -/
namespace Hex.Honey.Charge
open Finset Series

def seeds (r : ℕ) := if r=0 then 2 else if r=1 then 4 else if r=2 then 10 else 28

def column (A : Finset Pt) (x : ℤ) := (A.filter fun p => p.1=x).card

def single (A : Finset Pt) (p : Pt) :=
  p ∈ A ∧ ∀ q ∈ A, q.1=p.1 → q=p

instance (A : Finset Pt) (p : Pt) : Decidable (single A p) := by unfold single;infer_instance

def prior (A : Finset Pt) (p : Pt) :=
  p+(-3,0) ∈ A ∧ p+(-3,-1) ∈ A

def nextPair (A : Finset Pt) (p : Pt) (b : Bool) :=
  if b then p+(3,0) ∈ A ∧ p+(3,1) ∈ A else p+(3,-3) ∈ A ∧ p+(3,-4) ∈ A

instance (A : Finset Pt) (p : Pt) (b : Bool) : Decidable (nextPair A p b) := by
  unfold nextPair
  infer_instance

def pureTag (i : Fin 6) (b : Bool) :=
  if b then 4 ≤ i.val else 2 ≤ i.val ∧ i.val < 4

instance (i : Fin 6) (b : Bool) : Decidable (pureTag i b) := by unfold pureTag;infer_instance

def center (P : Plate) : Pt := (3-P.w,P.d)

def baseCheck (P : Plate) (r : ℕ) :=
  Series.Guard P r false ∧ P.low= -1 ∧ 2 ≤ P.d ∧ 7 ≤ P.w ∧
    (r=0 → ∀ p ∈ P.body, ¬single P.body p) ∧
    (0<r → column P.body (-P.w+5) ≠ 4)

instance (P : Plate) (r : ℕ) : Decidable (baseCheck P r) := by
  unfold baseCheck;infer_instance

def stepCheck (P : Plate) (i : Fin 6) :=
  Series.Guard P 0 true ∧ P.low= -1 ∧ 2 ≤ P.d ∧ 12 ≤ P.w ∧
  column P.body (-5)=4 ∧ single P.body (center P) ∧
  (∀ p ∈ P.body, single P.body p → p=center P) ∧
  ∀ b, nextPair P.body (center P) b → pureTag i b

instance (P : Plate) (i : Fin 6) : Decidable (stepCheck P i) := by
  unfold stepCheck;infer_instance

structure BaseTile (P : Plate) (r : ℕ) : Prop where
  check : baseCheck P r
  built : Built P.body r 0

structure MoreTile (P : Plate) (i : Fin 6) : Prop where
  check : stepCheck P i
  piece : Piece (P.body.image (· + P.exit)) P.exit

variable {P : Plate} {r n : ℕ} {A : Finset Pt} {i : Fin 6}

theorem make_more {Z : List Pt} (g : stepCheck P i)
    (f : P.face=Z.map (· - P.exit)) (a : Piece Z.toFinset P.exit) : MoreTile P i := by
  refine ⟨g,?_⟩
  have y : P.body.image (· + P.exit)=Z.toFinset := by
    rw [Plate.body,f]
    ext p
    simp only [mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
      simpa
    intro h
    exact ⟨_,⟨_,h,rfl⟩,sub_add_cancel _ _⟩
  rw [y]
  exact a

theorem MoreTile.extend (b : MoreTile P i) (a : Built A r n) : Built (P.put A) r (n+1) := by
  obtain ⟨U,x,d,p,t,h,l⟩ := a
  obtain ⟨V,y,e,q,s,u,h',e',m⟩ := b.piece
  have z : Seam U V 0 := ⟨h,h',t,s⟩
  have k : lineEnd (paste U V).C P.exit := by
    refine ⟨.inr e'.1,?_⟩
    rintro w (v|v)
    · have r := (h.2 w v).1
      change w.1 ≤ 0 at r
      have t := b.check.2.2.2.1
      simp only [Plate.exit]
      omega
    exact e'.2 _ v
  let T := relocate (-P.exit) (paste U V)
  have gt : lineEnd T.C 0 := by
    constructor
    · simpa [T,relocate,shift] using k.1
    intro w j
    obtain ⟨t1,t2⟩ := k.2 _ j
    simp only [Prod.fst_sub,Prod.fst_neg,Prod.snd_sub,Prod.snd_neg,
      Prod.fst_zero,Prod.snd_zero] at t1 t2 ⊢
    omega
  unfold Built
  rw [show 22+9*r+35*(n+1)=22+9*r+35*n+35 by omega]
  refine ⟨T,?_,(Disk.join d e 0 h h').translate _,shift_perfect _ (z.perfect p q),?_,gt,
    l.advance m p q z u⟩
  · funext w
    apply propext
    change (U.C (w - -P.exit) ∨ V.C (w - -P.exit)) ↔ w ∈ P.put A
    rw [x,y,sub_neg_eq_add,mem_put]
    simp [areaOf,or_comm]
  change (paste U V).M (0 - -P.exit) (0 - -P.exit)
  rw [zero_sub,neg_neg]
  exact .inr u

theorem Built.best (a : Built A r n) (h : r<4) : Optimal A (3+r+4*n) ∧ ClosedLaw A r n := by
  obtain ⟨S,x,d,p,_,_,l⟩ := a
  obtain ⟨C,y,w,e,q⟩ := physical d p
  have eq : C=A := by ext v;exact Iff.of_eq (congrFun (y.symm.trans x) v)
  subst C
  have g := l.close d p x
  refine ⟨⟨e,q,forcing_of_bins ((g.support _).mpr (by omega)) ?_,?_⟩,g⟩
  · intro j less
    exact Nat.eq_zero_of_not_pos fun b => less.not_ge ((g.support _).mp b).1
  rw [w,formula]
  have := ceil_formula (show 3≤3+r+4*n by omega)
  omega

end Hex.Honey.Charge
