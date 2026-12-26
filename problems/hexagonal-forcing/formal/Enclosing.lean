import DiskFlat
import Mathlib.Data.Int.Interval

/-! Any finite nonempty collection of cells fits inside a larger disk.
We certify an enclosing axial rectangle by inserting cells in lexicographic order. -/
namespace Hex.Honey
open Finset
variable {A : Finset Pt} {p : Pt}

def Steps (A : Finset Pt) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, (q.1 < p.1 → p+dir 3 ∈ A) ∧
      (q.1=p.1 → q.2 < p.2 → p+dir 4 ∈ A)

theorem has_last (n : A.Nonempty) : ∃ p, lineEnd (· ∈ A) p := by
  obtain ⟨a,m,u⟩ := exists_max_image A Prod.fst n
  obtain ⟨p,h,k⟩ := exists_max_image (A.filter fun b => b.1=a.1) Prod.snd
    ⟨a,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨v,t⟩ := mem_filter.mp h
  refine ⟨p,v,fun b mb => ⟨t.symm ▸ u b mb,fun g => ?_⟩⟩
  exact k b (mem_filter.mpr ⟨mb,g.trans t⟩)

theorem Steps.without (s : Steps A) (e : lineEnd (· ∈ A) p) : Steps (A.erase p) := by
  intro a m b n
  obtain ⟨_,ma⟩ := mem_erase.mp m
  obtain ⟨_,mb⟩ := mem_erase.mp n
  obtain ⟨x,y⟩ := e.2 a ma
  obtain ⟨v,w⟩ := s _ ma _ mb
  constructor
  · intro h
    refine mem_erase.mpr ⟨?_,v h⟩
    intro r
    have t : a.1 + -1 = p.1 := congrArg Prod.fst r
    omega
  · intro h z
    refine mem_erase.mpr ⟨?_,w h z⟩
    intro r
    have t : a.1 + 0 = p.1 := congrArg Prod.fst r
    have u : a.2 + -1 = p.2 := congrArg Prod.snd r
    omega

set_option maxHeartbeats 1600000 in
theorem Steps.arc (s : Steps A) (e : lineEnd (· ∈ A) p) (n : (A.erase p).Nonempty) :
    ArcOfSides (· ∈ A.erase p) p := by
  have arcs (m : Mask) : m 0 ≠ true → m 1 ≠ true → m 5 ≠ true →
      (m 3=true ∨ m 4=true) → (m 2=true → m 3=true) →
      ∃ i w : I, 0 < w.val ∧ ∀ d : I, m d=true ↔ (d.val+6-i.val)%6 < w.val := by
    revert m
    apply cases6
    decide +kernel
  have prev (i : I) (h : p+dir i ∈ A) : p+dir i ∈ A.erase p :=
    mem_erase.mpr ⟨(Adj.ne ⟨i,rfl⟩).symm,h⟩
  have f := arcs (ringBits (A.erase p) p)
  simp only [ne_eq,true_bits] at f
  apply f
  · intro h
    have t : p.1 + 1 ≤ p.1 := (e.2 _ (mem_erase.mp h).2).1
    omega
  · intro h
    have t : p.2 + 1 ≤ p.2 := (e.2 _ (mem_erase.mp h).2).2 (add_zero _)
    omega
  · intro h
    have t : p.1 + 1 ≤ p.1 := (e.2 _ (mem_erase.mp h).2).1
    omega
  · obtain ⟨q,hq⟩ := n
    obtain ⟨ne,m⟩ := mem_erase.mp hq
    obtain ⟨u,w⟩ := s _ e.1 _ m
    obtain ⟨a,b⟩ := e.2 q m
    rcases lt_or_eq_of_le a with t|t
    · exact .inl (prev 3 (u t))
    · exact .inr (prev 4 (w t (lt_of_le_of_ne (b t) (fun d => ne (Prod.ext t d)))))
  · intro h
    exact prev 3 ((s _ e.1 _ (mem_erase.mp h).2).1 (show p.1 + -1 < p.1 by omega))

theorem Steps.flat (s : Steps A) (n : A.Nonempty) : Flat A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨p,h⟩ := has_last n
    rcases (A.erase p).eq_empty_or_nonempty with g|g
    · have u := insert_erase h.1
      rw [g] at u
      rw [← u]
      exact flat_one _
    · have t := ih _ (erase_ssubset h.1) (s.without h) g
      have u := t.byArc (notMem_erase p _) (s.arc h g)
      rwa [insert_erase h.1] at u

theorem enclosing (n : A.Nonempty) : ∃ D, A ⊆ D ∧ Flat D := by
  obtain ⟨a,_,ma⟩ := exists_min_image A Prod.fst n
  obtain ⟨b,_,mb⟩ := exists_max_image A Prod.fst n
  obtain ⟨c,_,mc⟩ := exists_min_image A Prod.snd n
  obtain ⟨d,_,md⟩ := exists_max_image A Prod.snd n
  let D := Icc a.1 b.1 ×ˢ Icc c.2 d.2
  have sub : A ⊆ D := fun p m => mem_product.mpr
    ⟨mem_Icc.mpr ⟨ma _ m,mb _ m⟩,mem_Icc.mpr ⟨mc _ m,md _ m⟩⟩
  refine ⟨D,sub,Steps.flat ?_ (n.mono sub)⟩
  intro p mp q mq
  simp only [D,mem_product,mem_Icc] at mp mq ⊢
  show (_ → (a.1 ≤ p.1 + -1 ∧ p.1 + -1 ≤ b.1) ∧ c.2 ≤ p.2 + 0 ∧ p.2 + 0 ≤ d.2) ∧
    (_ → _ → (a.1 ≤ p.1 + 0 ∧ p.1 + 0 ≤ b.1) ∧ c.2 ≤ p.2 + -1 ∧ p.2 + -1 ≤ d.2)
  omega
end Hex.Honey
