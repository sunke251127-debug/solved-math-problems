import TreeSpanning

/-! An even edge set never crosses a cut exactly once. -/
namespace Hex
open Finset
open scoped Classical

namespace Net
variable {α β γ δ : Type} {G : Net α β} {A : Finset α} {E : Finset β} {n : ℕ}
variable {T : Finset β} {via : β → Finset β} {v : α} {e : β}

variable {F : Finset β}

theorem Good.even_cut [DecidableEq α] (g : G.Good A E) (s : F ⊆ E)
    (even : ∀ v, G.degree F v % 2 = 0) (h : e ∈ F)
    (P : α → Prop) (ok : ∀ t ∈ F, t ≠ e → (P (G.left t) ↔ P (G.right t))) :
    P (G.left e) ↔ P (G.right e) := by
  let f (v) := if P v then 1 else (0:ℕ)
  let w (t) := f (G.left t)+f (G.right t)
  have row (v) : ∑ t ∈ F, (if G.hit v t then f v else 0) = G.degree F v * f v := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,degree]
  have col (t) (m : t ∈ F) : ∑ v ∈ A, (if G.hit v t then f v else 0) = w t := by
    obtain ⟨l,r,d⟩ := g.sub _ (s m)
    have q : A.filter (fun v => G.hit v t) = {G.left t,G.right t} := by
      ext v
      simp only [mem_filter,hit,mem_insert,mem_singleton]
      grind
    rw [← sum_filter,q,sum_pair d]
  have total : 2 ∣ ∑ t ∈ F, w t := by
    rw [← sum_congr rfl col,sum_comm]
    exact dvd_sum fun v _ => by rw [row]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (even v)) _
  have rest : 2 ∣ ∑ t ∈ F.erase e, w t := by
    apply dvd_sum
    intro t a
    obtain ⟨ne,m⟩ := mem_erase.mp a
    have b : f (G.left t)=f (G.right t) := by simp only [f,ok t m ne]
    rw [show w t=f (G.left t)+f (G.right t) from rfl,b,← two_mul]
    exact dvd_mul_right _ _
  rw [← add_sum_erase _ _ h] at total
  have b : 2 ∣ w e := (Nat.dvd_add_iff_left rest).mpr total
  unfold w f at b
  split_ifs at b <;> simp_all only [iff_true,iff_false,not_true_eq_false] <;> omega

theorem Good.chord_routes [DecidableEq α] [DecidableEq β] (g : G.Good A E) (t : G.Good A T) (z : T.card+1=A.card)
    (s : F ⊆ E) (h : e ∈ F) (r : F ⊆ insert e T) (even : ∀ v, G.degree F v % 2=0)
    (P : α → Prop) (ok : ∀ b ∈ T, b ∈ F → (P (G.left b) ↔ P (G.right b))) (start : P (G.left e)) :
    ∀ v ∈ G.verticesOf F, P v := by
  have agree (b) (m : b ∈ F) : P (G.left b) ↔ P (G.right b) := by
    rcases mem_insert.mp (r m) with rfl|u
    · exact g.even_cut s even h P (fun d md ne =>
        ok d ((mem_insert.mp (r md)).resolve_left ne) md)
    exact ok b u m
  let U := F.filter fun b => ¬P (G.left b)
  have eq : U=∅ := by
    apply t.tree_trivial z (g.sub _ (s h)).1
    apply mem_cycles.mpr
    constructor
    · intro b m
      obtain ⟨d,no⟩ := mem_filter.mp m
      exact (mem_insert.mp (r d)).resolve_left (fun a => no (a ▸ start))
    intro x _ _
    have q : U.filter (G.hit x)=if P x then ∅ else F.filter (G.hit x) := by
      ext b
      have imp (m : b ∈ F) (hit : G.hit x b) : P (G.left b) ↔ P x :=
        hit.elim (fun e => e ▸ Iff.rfl) fun e => e ▸ agree b m
      simp only [U,mem_filter]
      split <;> simp only [mem_filter,notMem_empty] <;> grind
    rw [degree,q]
    split
    · simp
    exact even _
  intro v m
  obtain ⟨b,u,j⟩ := uses_vertex.mp m
  have yes : P (G.left b) := by
    by_contra no
    have mb : b ∈ U := mem_filter.mpr ⟨u,no⟩
    rw [eq] at mb
    exact notMem_empty _ mb
  exact j.elim (fun d => d ▸ yes) fun d => d ▸ (agree _ u).mp yes

end Net
end Hex
