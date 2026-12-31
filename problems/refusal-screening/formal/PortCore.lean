import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A matching system. U is the bank blocked by the selected Z.
For the left half this exchanges the names of the two endpoints. -/
namespace Screening.Ports
open Finset
variable {K J : Type} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]

structure Scheme (K J : Type) where
  u : K × J → K
  v : K × J → K
  iu : ∀ k, Function.Injective (fun j => u (k,j))
  iv : ∀ k, Function.Injective (fun j => v (k,j))
  induced : ∀ (e : K × J) k i j, u e = u (k,i) → v e = v (k,j) → e = (k,i) ∧ i = j

structure Status (K J : Type) where
  U : Finset K
  V : Finset K
  Z : Finset K
  D : Finset K
  P : Finset (K × J)
  paid : ℕ

variable (g : Scheme K J) (s : Status K J)

def active (s : Status K J) (p : K × J) : Prop := p ∈ s.P ∧ p.1 ∈ s.D

def cost (s : Status K J) :=
  s.paid + (Fintype.card K - s.D.card) + (Fintype.card K - s.Z.card) +
  (Fintype.card K - s.U.card) + (Fintype.card K - s.V.card) +
  (Fintype.card (K × J) - s.P.card)

def price (n q C : ℕ) := C + 2*(n-1) + (2*n-q)

def fiber (g : K × J → K) (k : K) (U : Finset K) : Finset J :=
  univ.filter (fun i => g (k,i) ∈ U)

def allowed (g : K × J → K) (k : K) (U : Finset K) :=
  ∀ y ∈ U, ∃ i, g (k,i) = y

def inside (g : Scheme K J) (s : Status K J) (k : K) :=
    allowed g.u k s.U ∧ allowed g.v k s.V ∧ allowed g.u k s.Z

/-- Necessary conditions if no conflict or internal successful path exists. -/
structure Clear (g : Scheme K J) (s : Status K J) (C : ℕ) : Prop where
  slots : C ≤ s.paid
  decoded : s.paid ≥ C + 2*Fintype.card K ∨ ∃ k, inside g s k
  heads : s.D.card ≤ 1
  marks : s.Z.card ≤ 1
  sep : ∀ x ∈ s.Z, x ∉ s.U
  internal : ∀ p ∈ s.P, g.u p ∈ s.U → g.v p ∉ s.V ∧ p.1 ∉ s.D

variable {g s}

omit [Fintype K] [DecidableEq J] in
lemma imageFiber {f : K × J → K} {k : K} {X : Finset K} (h : allowed f k X) :
    (fiber f k X).image (fun j => f (k,j)) = X := by
  ext x
  simp only [fiber,mem_image,mem_filter,mem_univ,true_and]
  exact ⟨by rintro ⟨j,t,rfl⟩;exact t, fun t => by
      obtain ⟨i,rfl⟩ := h x t
      exact ⟨i,t,rfl⟩⟩

omit [Fintype K] [DecidableEq J] in
lemma sizeFiber {f : K × J → K} {k : K} {X : Finset K}
    (i : Function.Injective (fun j => f (k,j))) (h : allowed f k X) :
    (fiber f k X).card = X.card := by
  calc
    _ = ((fiber f k X).image (fun j => f (k,j))).card :=
      (card_image_of_injective _ i).symm
    _ = X.card := by rw [imageFiber h]

def missing (s : Status K J) := univ \ s.P

lemma missed (s : Status K J) :
    (missing s).card = Fintype.card (K × J) - s.P.card := by
  rw [missing,card_sdiff_of_subset (subset_univ s.P),card_univ]

def crossed (g : Scheme K J) (s : Status K J) (k : K) :=
    (fiber g.u k s.U ∩ fiber g.v k s.V).image (fun i => (k,i))

lemma mustMiss {C : ℕ} (h : Clear g s C) (k : K) :
    crossed g s k ⊆ missing s := by
  intro p ep
  obtain ⟨i,u,rfl⟩ := mem_image.mp ep
  obtain ⟨a,b⟩ := mem_inter.mp u
  refine mem_sdiff.mpr ⟨mem_univ _, fun t => ?_⟩
  exact (h.internal (k,i) t (mem_filter.mp a).2).1 (mem_filter.mp b).2

omit [Fintype K] in
lemma crossing {k : K} (d : inside g s k) :
    s.U.card+s.V.card ≤ Fintype.card J + (crossed g s k).card := by
  let A := fiber g.u k s.U
  let B := fiber g.v k s.V
  have h₁ : A.card = s.U.card := sizeFiber (g.iu k) d.1
  have h₂ : B.card = s.V.card := sizeFiber (g.iv k) d.2.1
  have h₃ : (crossed g s k).card = (A ∩ B).card :=
    card_image_of_injective _ (by intro a b e;exact congrArg Prod.snd e)
  have h₄ := card_union_add_card_inter A B
  have h₅ := card_le_univ (A ∪ B)
  omega

omit [DecidableEq K] [DecidableEq J] in
lemma rank (g : Scheme K J) (k : K) : Fintype.card J ≤ Fintype.card K :=
  Fintype.card_le_of_injective _ (g.iu k)

theorem lower [Nonempty K] {C : ℕ} (h : Clear g s C) :
    price (Fintype.card K) (Fintype.card J) C ≤ cost s := by
  have np := Fintype.card_pos (α := K)
  have head := h.heads
  have mark := h.marks
  have sp := h.slots
  unfold cost price
  rcases h.decoded with high|⟨k,d⟩
  · omega
  · have c := crossing d
    have m := card_le_card (mustMiss h k)
    have r := rank g k
    rw [missed] at m
    omega

theorem expose [Nonempty K] [Nonempty J] {C : ℕ} (h : Clear g s C)
    (a : cost s ≤ price (Fintype.card K) (Fintype.card J) C) :
    ∃ p, active s p := by
  have np := Fintype.card_pos (α := K)
  have qp := Fintype.card_pos (α := J)
  have head := h.heads
  have mark := h.marks
  have sp := h.slots
  unfold cost price at a
  rcases h.decoded with high|⟨k,d⟩
  · omega
  have c := crossing d
  have z := mustMiss h k
  have m := card_le_card z
  have r := rank g k
  have w := missed s
  have eq : crossed g s k = missing s := eq_of_subset_of_card_le z (by omega)
  have nd : s.D.Nonempty := card_pos.mp (by omega)
  have nz : s.Z.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,dx⟩ := nd
  obtain ⟨y,zy⟩ := nz
  obtain ⟨i,hi⟩ := d.2.2 y zy
  refine ⟨(x,i),?_,dx⟩
  by_contra bad
  have mem : (x,i) ∈ missing s := mem_sdiff.mpr ⟨mem_univ _,bad⟩
  rw [← eq] at mem
  obtain ⟨j,f,e⟩ := mem_image.mp mem
  have ji : j = i := congrArg Prod.snd e
  subst j
  apply h.sep y zy
  rw [← hi]
  exact (mem_filter.mp (mem_inter.mp f).1).2

end Screening.Ports
