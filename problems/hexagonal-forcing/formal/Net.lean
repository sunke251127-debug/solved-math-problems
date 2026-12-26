import Basics
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Elementary cycle-space counting, valid for any finite loopless connected
graph. We count parity signatures after omitting a fixed vertex, so that
the set of signatures has no constraint. -/
namespace Hex
open Finset
open scoped symmDiff

variable {α β : Type} [DecidableEq α] [DecidableEq β]

structure Net (α β : Type) where
  left : β → α
  right : β → α

namespace Net
variable (G : Net α β) (V : Finset α) (E : Finset β)

def Connects : Prop :=
  ∀ P : α → Prop, (∀ e ∈ E, P (G.left e) ↔ P (G.right e)) →
    ∀ x ∈ V, P x → ∀ y ∈ V, P y

-- No vertices not incident to the network are included.
structure Good : Prop where
  sub : ∀ e ∈ E, G.left e ∈ V ∧ G.right e ∈ V ∧ G.left e ≠ G.right e
  conn : G.Connects V E

def hit (v : α) (e : β) := G.left e = v ∨ G.right e = v
instance (v : α) : DecidablePred (G.hit v) := fun e => by unfold hit; infer_instance

def degree (v : α) := (E.filter (G.hit v)).card
def trace : Finset α := V.filter fun a => G.degree E a % 2 = 1
def cycles (v : α) : Finset (Finset β) :=
  E.powerset.filter fun X => G.trace (V.erase v) X = ∅

variable {G V E} {D F : Finset β} {x y : α}
theorem xor_subset (d : D ⊆ E) (f : F ⊆ E) : D ∆ F ⊆ E :=
  Finset.symmDiff_subset_union.trans (union_subset d f)

theorem parity_diff (D F : Finset β) :
    (D ∆ F).card % 2 = (D.card + F.card) % 2 := by
  have hd : Disjoint (D \ F) (F \ D) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  change ((D \ F) ∪ (F \ D)).card % 2 = _
  rw [card_union_of_disjoint hd]
  have := card_sdiff_add_card_inter D F
  have h := card_sdiff_add_card_inter F D
  rw [inter_comm] at h
  omega

theorem trace_diff (G : Net α β) (V : Finset α) (D F : Finset β) :
    G.trace V (D ∆ F) = G.trace V D ∆ G.trace V F := by
  ext a
  have H : ((D ∆ F).filter (G.hit a)) = (D.filter (G.hit a)) ∆ (F.filter (G.hit a)) := by
    ext e
    simp only [mem_symmDiff,mem_filter]
    tauto
  simp only [trace,degree,mem_filter,mem_symmDiff,H,parity_diff]
  by_cases h : a ∈ V <;> simp only [h,true_and,false_and,false_or]
  omega

omit [DecidableEq β] in
@[simp] theorem trace_nil (G : Net α β) (V : Finset α) : G.trace V ∅ = ∅ := by
  ext x; simp [trace,degree]

omit [DecidableEq β] in
theorem point (G : Net α β) (V : Finset α) (e : β) (v : α) :
    v ∈ G.trace V {e} ↔ v ∈ V ∧ (G.left e=v ∨ G.right e=v) := by
  by_cases h : G.hit v e
  · simp [trace,degree,filter_singleton,h,show G.left e=v ∨ G.right e=v from h]
  · simp [trace,degree,filter_singleton,h,show ¬ (G.left e=v ∨ G.right e=v) from h]

/-- A path gives any one requested odd endpoint away from the root. -/
theorem Good.singleton (h : G.Good V E) (hx : x ∈ V) (hy : y ∈ V) (ne : y ≠ x) :
    ∃ F ⊆ E, G.trace (V.erase x) F = {y} := by
  let P (a : α) := ∃ F ⊆ E, ∀ v, v ∈ G.trace (V.erase x) F ↔ v ≠ x ∧ v = a
  have step (a b : α) (e : β) (he : e ∈ E) (hm₀ : a ∈ V) (hm : b ∈ V)
      (hn : a ≠ b) (edge : ∀ v, G.hit v e ↔ a=v ∨ b=v) (ha : P a) : P b := by
    obtain ⟨F,hf,p⟩ := ha
    refine ⟨F ∆ {e},xor_subset hf (singleton_subset_iff.mpr he),?_⟩
    intro v
    rw [trace_diff,mem_symmDiff,p,G.point]
    change _ ∧ ¬(v ∈ V.erase x ∧ G.hit v e) ∨ (v ∈ V.erase x ∧ G.hit v e) ∧ _ ↔ _
    rw [edge,mem_erase]
    grind
  have prop : ∀ e ∈ E, P (G.left e) ↔ P (G.right e) := by
    intro e he
    obtain ⟨l,r,t⟩ := h.sub e he
    exact ⟨step _ _ e he l r t (fun _ => Iff.rfl),step _ _ e he r l t.symm (fun _ => or_comm)⟩
  obtain ⟨F,m,q⟩ := h.conn P prop x hx ⟨∅,empty_subset _,by simp⟩ y hy
  refine ⟨F,m,?_⟩
  ext v
  rw [q,mem_singleton]
  grind

theorem Good.represent (h : G.Good V E) (hx : x ∈ V) {A : Finset α} (ha : A ⊆ V.erase x) :
    ∃ F ⊆ E, G.trace (V.erase x) F = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,trace_nil ..⟩
  | @insert a A na ih =>
    rw [insert_subset_iff] at ha
    obtain ⟨ne,m⟩ := mem_erase.mp ha.1
    obtain ⟨D,hd,d⟩ := h.singleton hx m ne
    obtain ⟨F,hf,f⟩ := ih ha.2
    refine ⟨D ∆ F,xor_subset hd hf,?_⟩
    rw [trace_diff,d,f,symmDiff_eq_union (disjoint_singleton_left.mpr na),singleton_union]

theorem Good.count (h : G.Good V E) (hx : x ∈ V) :
    2 ^ E.card = 2 ^ (V.card-1) * (G.cycles V E x).card := by
  let T := G.trace (V.erase x)
  have maps : Set.MapsTo T (↑E.powerset) (↑(V.erase x).powerset) :=
    fun _ _ => mem_powerset.mpr (filter_subset ..)
  have fibre (A) (ha : A ∈ (V.erase x).powerset) :
      (E.powerset.filter (fun s => T s=A)).card = (G.cycles V E x).card := by
    obtain ⟨F,sub,eq⟩ := h.represent hx (mem_powerset.mp ha)
    refine card_bij' (fun s _ => s ∆ F) (fun s _ => s ∆ F) ?_ ?_
      (fun _ _ => symmDiff_symmDiff_cancel_right ..) (fun _ _ => symmDiff_symmDiff_cancel_right ..)
    · intro s hs
      obtain ⟨m,he⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_powerset.mpr (xor_subset (mem_powerset.mp m) sub),?_⟩
      rw [trace_diff,eq,Finset.symmDiff_eq_empty]
      exact he
    · intro s hs
      obtain ⟨m,he⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_powerset.mpr (xor_subset (mem_powerset.mp m) sub),?_⟩
      unfold T
      rw [trace_diff,he,eq]
      ext; simp [mem_symmDiff]
  have a := card_eq_sum_card_fiberwise maps
  rw [sum_congr rfl fibre,sum_const,card_powerset,card_powerset,card_erase_of_mem hx,
     nsmul_eq_mul,Nat.cast_id] at a
  exact a

theorem Good.min_edges (h : G.Good V E) (hx : x ∈ V) : V.card ≤ E.card + 1 := by
  have H := h.count hx
  have pos : 0 < (G.cycles V E x).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),trace_nil ..⟩⟩
  have z : 2^(V.card-1) ≤ 2^E.card := H ▸ Nat.le_mul_of_pos_right _ pos
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
  omega

end Net
end Hex
