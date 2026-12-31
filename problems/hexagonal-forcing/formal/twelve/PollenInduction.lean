import PollenLinks

/-! Induction on the test tree. A correct plan cannot finish on a mixed set. A question about a size outside the table wastes one turn on every surviving row. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}
variable {B : Ledger} {w : Price}

def Trust (p : Scale) (B : Ledger) (C : List Column) :=
  ∀ i, i<2048 → ∃ q, Verified p B C i q

def Estimates (p : Scale) (B : Ledger) (a : Survey) (t : Plan) : Prop :=
  ∀ {i h}, i<2048 → Classifies p t a (active (B i).bits) →
    t.Bounded a (active (B i).bits) h → (B i).Meets h (paid p t a (active (B i).bits))

theorem next_step (v : z.matches a) (r : Move p B w z q (mass p (active w.bits)))
    (ih : ∀ j, Estimates p B a (f j))
    (c : Classifies p (ask z.size f) a (active w.bits))
    (b : (ask z.size f).Bounded a (active w.bits) h) (y : 1≤h) :
    w.First p z.size h (paid p (ask z.size f) a (active w.bits)) := by
  let g := fun j => due p a f (active w.bits) z.size (z.offset+j)
  refine r.2.first (cost:=g) y ?_ (split_paid p a f _ z.size z.offset)
  intro j l
  have e : active (B (address z q j)).bits=same a (active w.bits) z.size (z.offset+j) := by
    change active (down B z q j).bits=_
    rw [r.1 _ (mem_range.mpr l),Column.cut v l]
  obtain ⟨u,d⟩ := branch c b (z.offset+j)
  rw [← e] at u d
  have k := ih _ (addr_ok z q j) u d
  rw [e] at k
  exact k

theorem Mixed.no_stop (r : Mixed p w i j) (c : Classifies p (finish n) a (active w.bits)) :
    False := by
  have u : n=p.label i := c i r.1
  have v : n=p.label j := c j r.2.1
  exact r.2.2 (u.symm.trans v)

theorem ask_bound (v : Desks a C) (r : Trust p B C)
    (ih : ∀ j, Estimates p B a (f j)) (u : i<2048)
    (c : Classifies p (ask m f) a (active (B i).bits))
    (b : (ask m f).Bounded a (active (B i).bits) h) :
    (B i).First p m h (paid p (ask m f) a (active (B i).bits)) := by
  obtain ⟨q,e⟩ := r i u
  rcases e with ⟨e₁,e₂,e₃,e₄,o⟩|⟨t,k,g⟩
  · simp [Price.First,Price.delay,Price.fee,o,e₁,e₂,e₃,e₄]
  have y := positive b ⟨_,t.1⟩
  by_cases a' : ∃ z ∈ C, z.size=m
  · obtain ⟨z,l,rfl⟩ := a'
    exact next_step (v.valid _ l) (g _ l) ih c b y
  obtain ⟨n,l,j⟩ := no_information c b
    (fun s w => v.silent m a' s (mem_filter.mp w).1)
  rw [j]
  exact (ih _ u n l).waste y k

theorem Trust.lower (v : Desks a C) (r : Trust p B C) (t : Plan) : Estimates p B a t := by
  induction t with
  | finish n =>
    intro i h u c _
    obtain ⟨_,g⟩ := r i u
    obtain ⟨e₁,e₂,e₃,e₄,_⟩ := g.resolve_right (fun k => k.1.no_stop c)
    simp [Price.Meets,e₁,e₂,e₃,e₄]
  | ask m f ih =>
    intro i h u c b
    exact (ask_bound v r ih u c b).meets

end Books.Sections.Policy.Pollen
end Hex.Honey
