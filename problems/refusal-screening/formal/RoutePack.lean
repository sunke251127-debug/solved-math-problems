import SeatBound

/-! Three disjoint layers, closed under splicing through a common
middle student. A packing is supplied as a list of disjoint routes. -/
namespace Screening.Layers

structure Net (σ : Type) where
  col : σ → Seat
  route : σ → σ → σ → Prop
  valid : ∀ {a b c}, route a b c → col a = .left ∧ col b = .middle ∧ col c = .right
  join : ∀ {a b c x z}, route a b c → route x b z → route a b z

end Screening.Layers

namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

def Blocks (D : Net σ) (T : Finset σ) : Prop :=
  ∀ ⦃a b c⦄, D.route a b c → a ∈ T ∨ b ∈ T ∨ c ∈ T

def Pivotal [DecidableEq σ] (D : Net σ) (K : ℕ) (e : σ) : Prop :=
  ∃ N : Finset σ, N.card ≤ K ∧ Blocks D N ∧ ¬ Blocks D (N.erase e)

theorem Pivotal.witness [DecidableEq σ] (h : Pivotal D K e) :
    ∃ N : Finset σ, N.card ≤ K ∧ Blocks D N ∧ ¬ Blocks D (N.erase e) ∧ e ∈ N := by
  obtain ⟨N,m,a,b⟩ := h
  refine ⟨N,m,a,b,?_⟩
  by_contra v
  exact b ((erase_eq_of_notMem v).symm ▸ a)

theorem miss (h : ¬Blocks D T) :
    ∃ a b c, D.route a b c ∧ a ∉ T ∧ b ∉ T ∧ c ∉ T := by
  unfold Blocks at h
  push Not at h
  exact h

structure Pack (D : Net σ) (V : Finset ι) (P : ι → Seat → σ) : Prop where
  path : ∀ i ∈ V, D.route (P i left) (P i middle) (P i right)
  apart : ∀ i ∈ V, ∀ j ∈ V, ∀ l k, P i l = P j k → i = j

theorem Pack.col (h : Pack D V P) (m : i ∈ V) (l : Seat) : D.col (P i l) = l := by
  have v := D.valid (h.path i m)
  cases l
  · exact v.1
  · exact v.2.1
  exact v.2.2

variable [DecidableEq σ]

def core (V : Finset ι) (P : ι → Seat → σ) :=
  V.biUnion fun i => {P i left,P i middle,P i right}

def pick (V : Finset ι) (P : ι → Seat → σ) (w : ι → Seat) :=
  V.image fun i => P i (w i)

theorem in_core (m : i ∈ V) (l : Seat) : P i l ∈ core V P := by
  refine mem_biUnion.mpr ⟨i,m,?_⟩
  cases l <;> simp

theorem Pack.locate (h : Pack D V P) (m : a ∈ core V P) (c : D.col a = l) :
    ∃ i ∈ V, a = P i l := by
  obtain ⟨i,u,v⟩ := mem_biUnion.mp m
  refine ⟨i,u,?_⟩
  simp only [mem_insert,mem_singleton] at v
  rcases v with v|v|v <;> subst a <;> rw [← c,h.col u]

theorem core_size (V : Finset ι) (P : ι → Seat → σ) :
    (core V P).card ≤ 3*V.card := by
  let C := fun i => ({P i left,P i middle,P i right} : Finset σ)
  refine card_biUnion_le.trans (le_trans (sum_le_sum (f := fun i => (C i).card)
    (g := fun _ => 3) ?_) ?_)
  · intro i _
    change ({P i left,P i middle,P i right} : Finset σ).card ≤ 3
    have v := card_insert_le (P i middle) {P i right}
    have u := card_insert_le (P i left) {P i middle,P i right}
    rw [card_singleton] at v
    omega
  simp [mul_comm]

theorem pick_core (w : ι → Seat) : pick V P w ⊆ core V P := by
  intro a m
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  exact in_core u _

theorem Pack.at_slot (h : Pack D V P) (m : i ∈ V) :
    P i l ∈ pick V P w ↔ w i = l := by
  constructor
  · intro p
    obtain ⟨j,u,v⟩ := mem_image.mp p
    obtain rfl := h.apart j u i m _ _ v
    exact ((h.col u _).symm.trans (congrArg D.col v)).trans (h.col u _)
  intro eq
  exact mem_image.mpr ⟨i,m,by rw [eq]⟩

theorem Pack.size (h : Pack D V P) (w : ι → Seat) : (pick V P w).card = V.card :=
  card_image_of_injOn fun i m j n => h.apart i m j n _ _

theorem Pack.extract (h : Pack D V P) (t : Blocks D T) :
    ∃ w, pick V P w ⊆ T := by
  letI : Nonempty Seat := ⟨left⟩
  have one (i) (m : i ∈ V) : ∃ l, P i l ∈ T := by
    rcases t (h.path i m) with a|a|a
    · exact ⟨left,a⟩
    · exact ⟨middle,a⟩
    exact ⟨right,a⟩
  choose! w hw using one
  refine ⟨w,?_⟩
  intro a m
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  exact hw i u

theorem Pack.min_le (h : Pack D V P) (t : Blocks D T) : V.card ≤ T.card := by
  obtain ⟨w,v⟩ := h.extract t
  exact (h.size w).symm.le.trans (card_le_card v)

theorem Pack.fit (h : Pack D V P) (t : Blocks D T) (b : T.card ≤ V.card) :
    ∃ w, pick V P w = T := by
  obtain ⟨w,v⟩ := h.extract t
  exact ⟨w,eq_of_subset_of_card_le v (b.trans (h.size w).symm.le)⟩

end Screening.Layers
