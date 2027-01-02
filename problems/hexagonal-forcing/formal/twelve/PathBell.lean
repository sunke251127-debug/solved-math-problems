import PathMask

/-! Bellman inequalities verified on subsets imply worst-case and sum bounds for every plan. Arbitrary repeated or uninformative questions are covered by the same induction. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

open Plan
variable {a : Survey} {C : List Column} {L : List ℕ} {B : Board} {w : Entry} {f : ℕ → Plan}
  {h q : ℕ} {z : Column}

def Predicts (B : Board) (a : Survey) (t : Plan) : Prop :=
  ∀ {i h}, i<2048 → t.Correct a (active (B i).bits) → t.Bounded a (active (B i).bits) h →
    (B i).height ≤ h ∧ (B i).price ≤ t.cost a (active (B i).bits)

theorem charge_link (v : z.matches a) (l : Link B L w z q)
    (ih : ∀ r, Predicts B a (f r))
    (c : (ask z.size f).Correct a (active w.bits))
    (b : (ask z.size f).Bounded a (active w.bits) h) (y : 1≤h) :
    w.height+surcharge w z.size L ≤ h ∧
      w.price+surcharge w z.size [64] ≤ (ask z.size f).cost a (active w.bits) := by
  have lower (j : ℕ) (p : j<4) :
      (child B z q j).height ≤ h-1 ∧
      (child B z q j).price ≤ bill a f (active w.bits) z.size (z.offset+j) := by
    have e : active (B (address z q j)).bits=same a (active w.bits) z.size (z.offset+j) := by
      change active (child B z q j).bits=_
      rw [l.1 _ (mem_range.mpr p),Column.cut v p]
    obtain ⟨g,t⟩ := step c b (z.offset+j)
    rw [← e] at g t
    have r := ih _ (addr_ok z q j) g t
    rw [e] at r
    exact r
  obtain ⟨h₀,e₀⟩ := lower 0 (by decide)
  obtain ⟨h₁,e₁⟩ := lower 1 (by decide)
  obtain ⟨h₂,e₂⟩ := lower 2 (by decide)
  obtain ⟨h₃,e₃⟩ := lower 3 (by decide)
  refine ⟨l.2.1.trans ?_,l.2.2.trans (le_trans ?_ (split_cost a f _ z.size z.offset))⟩
  · have := max_le (max_le h₀ h₁) (max_le h₂ h₃)
    omega
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e₀ e₁) e₂) e₃) _

def Certificate (B : Board) (C : List Column) (L : List ℕ) :=
  ∀ i, i<2048 → ∃ q, SoundAt B C L i q

theorem charge_step (v : Desks a C) (r : Certificate B C L)
    (ih : ∀ z, Predicts B a (f z)) (u : i<2048)
    (c : (ask m f).Correct a (active (B i).bits))
    (b : (ask m f).Bounded a (active (B i).bits) h) :
    (B i).height+surcharge (B i) m L ≤ h ∧
      (B i).price+surcharge (B i) m [64] ≤ (ask m f).cost a (active (B i).bits) := by
  obtain ⟨q,e⟩ := r i u
  rcases e with ⟨p,x,w⟩|⟨n,y⟩
  · simp [p,x,surcharge,w]
  have p := positive b (card_pos.mp (by omega))
  by_cases t : ∃ z ∈ C, z.size=m
  · obtain ⟨z,o,rfl⟩ := t
    exact charge_link (v.valid _ o) (y _ o) ih c b p
  obtain ⟨c₀,b₀,k⟩ := ignored c b
    (fun j w => v.silent m t j (mem_filter.mp w).1)
  obtain ⟨r₁,r₂⟩ := ih _ u c₀ b₀
  have := fee_le (B i) m L
  have := fee_le (B i) m [64]
  omega

theorem Certificate.lower (v : Desks a C) (r : Certificate B C L)
    (t : Plan) : Predicts B a t := by
  induction t with
  | finish j =>
    intro i h u c _
    obtain ⟨_,p⟩ := r _ u
    obtain ⟨p,q,_⟩ := p.resolve_right (fun b => (not_lt.mpr (stop c)) b.1)
    simp [p,q]
  | ask m f ih =>
    intro i h u c b
    obtain ⟨p,q⟩ := charge_step v r ih u c b
    exact ⟨(Nat.le_add_right ..).trans p,(Nat.le_add_right ..).trans q⟩

end Books.Sections.Policy

end Hex.Honey
