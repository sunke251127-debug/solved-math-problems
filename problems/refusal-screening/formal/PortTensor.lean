import PortCore
/-! Product matching and decoding from repeated coordinate choices. -/
namespace Screening.Ports
open Finset
variable {A B I : Type}

def tensor (g : Scheme A B) (I : Type) : Scheme (I → A) (I → B) where
  u p i := g.u (p.1 i,p.2 i)
  v p i := g.v (p.1 i,p.2 i)
  iu k := by
    intro x y e
    exact funext fun j => g.iu (k j) (congrFun e j)
  iv k := by
    intro x y e
    exact funext fun j => g.iv (k j) (congrFun e j)
  induced e k x y a b := by
    have t (i : I) := g.induced (e.1 i,e.2 i) (k i) (x i) (y i)
      (congrFun a i) (congrFun b i)
    exact ⟨Prod.ext (funext fun i => congrArg Prod.fst (t i).1)
      (funext fun i => congrArg Prod.snd (t i).1),funext fun i => (t i).2⟩

def swap (g : Scheme A B) : Scheme A B where
  u := g.v
  v := g.u
  iu := g.iv
  iv := g.iu
  induced p k i j e f := by
    obtain ⟨d,rfl⟩ := g.induced p k j i f e
    exact ⟨d,rfl⟩

abbrev Copies (A I : Type) [Fintype A] [Fintype I] [DecidableEq I] :=
    Fin (2*Fintype.card (I → A))

variable [Fintype A] [Fintype I] [DecidableEq I]

def extra (D : I → Copies A I → Finset A) :=
  ∑ i, ∑ j, (1-(D i j).card)

def fees (D : I → Copies A I → Finset A) :=
  ∑ i, ∑ j, (Fintype.card A-(D i j).card)

def base (A I : Type) [Fintype A] [Fintype I] [DecidableEq I] :=
  Fintype.card I * (2 * Fintype.card (I → A)) * (Fintype.card A - 1)

lemma toll [Nonempty A] (D : I → Copies A I → Finset A)
    (h : ∀ i j, (D i j).card ≤ 1) : fees D = base A I + extra D := by
  have t (i : I) (j : Copies A I) :
    Fintype.card A - (D i j).card = Fintype.card A - 1 + (1-(D i j).card) := by
    have g := h i j
    have p := Fintype.card_pos (α := A)
    omega
  simp only [fees,t,sum_add_distrib]
  simp [Copies,base,extra,mul_assoc]

def permits (g : A × B → A) (D : I → Copies A I → Finset A)
    (U : Finset (I → A)) : Prop :=
  ∀ i j t, t ∈ D i j → ∀ y ∈ U, ∃ c, g (t,c) = y i

lemma decodeEnd {f : A × B → A} {D : I → Copies A I → Finset A}
    {U : Finset (I → A)} {k : I → A}
    (p : permits f D U) (h : ∀ i, ∃ j, k i ∈ D i j) :
    allowed (fun e : (I → A) × (I → B) => fun i => f (e.1 i,e.2 i)) k U := by
  intro y mem
  have c (i : I) : ∃ z, f (k i,z) = y i := by
    obtain ⟨j,a⟩ := h i
    exact p i j (k i) a y mem
  choose z hz using c
  exact ⟨z,funext hz⟩

theorem decode [Nonempty A] (g : Scheme A B) (s : Status (I → A) (I → B))
    (D : I → Copies A I → Finset A) (a : s.paid = fees D)
    (h : ∀ i j, (D i j).card ≤ 1)
    (u : permits g.u D s.U) (v : permits g.v D s.V) (z : permits g.u D s.Z) :
    base A I ≤ s.paid ∧
    (s.paid ≥ base A I + 2*Fintype.card (I → A) ∨ ∃ k, inside (tensor g I) s k) := by
  rw [a,toll D h]
  refine ⟨Nat.le_add_right _ _,?_⟩
  by_cases all : ∀ i, ∃ t j, t ∈ D i j
  · choose k hk using all
    exact Or.inr ⟨k,decodeEnd u hk,decodeEnd v hk,decodeEnd z hk⟩
  · push Not at all
    obtain ⟨i,m⟩ := all
    have emp (j) : D i j = ∅ := by
      ext x
      simp [m x j]
    have loss : 2*Fintype.card (I → A) ≤ extra D := by
      unfold extra
      refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, (1-(D i j).card))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
      simp [emp,Copies]
    exact Or.inl (Nat.add_le_add_left loss _)

theorem choices (g : Scheme A B) (e : (I → A) × (I → B)) :
    ∃ D : I → Copies A I → Finset A, fees D = base A I ∧
      (∀ i j, D i j = {e.1 i}) ∧
      (∀ s, inside (tensor g I) s e.1 →
          permits g.u D s.U ∧ permits g.v D s.V ∧ permits g.u D s.Z) := by
  let D := fun (i : I) (_ : Copies A I) => ({e.1 i} : Finset A)
  have rule (f : A × B → A) (U : Finset (I → A))
      (p : allowed (fun x : (I → A) × (I → B) => fun i => f (x.1 i,x.2 i)) e.1 U) :
      permits f D U := by
    intro i j t a y h
    obtain ⟨c,rfl⟩ := p y h
    rw [mem_singleton.mp a]
    exact ⟨c i,rfl⟩
  refine ⟨D,?_,fun _ _ => rfl,?_⟩
  · simp [D,fees,Copies,base,mul_assoc]
  · intro s h
    exact ⟨rule g.u _ h.1,rule g.v _ h.2.1,rule g.u _ h.2.2⟩
end Screening.Ports
