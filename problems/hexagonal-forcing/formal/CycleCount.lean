import Net
namespace Hex.Net
open Finset
open scoped symmDiff
variable {α β γ : Type} [DecidableEq α] [DecidableEq β]
variable {G : Net α β} {V W : Finset α} {E D F : Finset β} {x y : α}

omit [DecidableEq β] in
theorem mem_cycles : F ∈ G.cycles V E x ↔ F ⊆ E ∧
    ∀ v ∈ V, v ≠ x → G.degree F v % 2=0 := by
  rw [cycles,mem_filter,mem_powerset]
  refine and_congr_right fun _ => ?_
  constructor
  · intro a v hv ne
    by_contra h
    have k : v ∈ G.trace (V.erase x) F :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hv⟩,by omega⟩
    rw [a] at k
    exact notMem_empty v k
  · intro h
    ext v
    rw [trace,mem_filter,mem_erase]
    simp only [notMem_empty,iff_false]
    exact fun a => Nat.zero_ne_one ((h v a.1.2 a.1.1).symm.trans a.2)

omit [DecidableEq β] in
theorem lift_cycle (h : G.Good V E) (sub : E ⊆ D)
    (hc : F ∈ G.cycles V E x) : F ∈ G.cycles W D x := by
  obtain ⟨a,b⟩ := mem_cycles.mp hc
  refine mem_cycles.mpr ⟨a.trans sub,fun v _ ne => ?_⟩
  by_cases hv : v ∈ V
  · exact b v hv ne
  · have q : F.filter (G.hit v) = ∅ := by
      ext e
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨m,t⟩
      obtain ⟨l,r,_⟩ := h.sub e (a m)
      exact hv (t.elim (fun u => u ▸ l) fun u => u ▸ r)
    simp [degree,q]

theorem Good.cycle_size (h : G.Good V E) (hx : x ∈ V) :
    (G.cycles V E x).card = 2 ^ (E.card+1-V.card) := by
  have n : 0 < V.card := card_pos.mpr ⟨_,hx⟩
  have a := h.min_edges hx
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(V.card-1) by exact Nat.pow_pos (by decide))
  rw [← h.count hx,← pow_add,show V.card-1+(E.card+1-V.card)=E.card by omega]

theorem Good.on_cycle (h : G.Good V E) (hx : x ∈ V) {e : β} (he : e ∈ E)
    (conn : G.Connects V (E.erase e)) : ∃ F ∈ G.cycles V E x, e ∈ F := by
  have small : G.Good V (E.erase e) :=
    ⟨fun f m => h.sub _ (mem_erase.mp m).2,conn⟩
  by_contra! fail
  have sub : G.cycles V E x ⊆ G.cycles V (E.erase e) x := by
    intro F hf
    have a := mem_cycles.mp hf
    exact mem_cycles.mpr ⟨subset_erase.mpr ⟨a.1,fail F hf⟩,a.2⟩
  have le := card_le_card sub
  rw [h.cycle_size hx,small.cycle_size hx,Nat.pow_le_pow_iff_right (by decide : 1<2),
    card_erase_of_mem he] at le
  have m := small.min_edges hx
  rw [card_erase_of_mem he] at m
  have := card_pos.mpr (show E.Nonempty from ⟨e,he⟩)
  omega

variable {A : Finset γ} {rim : Finset γ → Finset β}

structure Complex (G : Net α β) (V : Finset α) (E : Finset β)
    (A : Finset γ) (rim : Finset γ → Finset β) : Prop where
  connected : G.Good V E
  inhabited : V.Nonempty
  inj : Function.Injective rim
  subset : ∀ D ⊆ A, rim D ⊆ E
  even : ∀ D ⊆ A, ∀ x, G.degree (rim D) x % 2=0

namespace Complex
variable (c : G.Complex V E A rim)
include c
theorem span_sub (x : α) : A.powerset.image rim ⊆ G.cycles V E x := by
  intro F h
  obtain ⟨D,b,rfl⟩ := mem_image.mp h
  have a := mem_powerset.mp b
  exact mem_cycles.mpr ⟨c.subset D a,fun v _ _ => c.even D a v⟩

theorem bound : A.card + V.card ≤ E.card + 1 := by
  obtain ⟨x,hx⟩ := c.inhabited
  have h := card_le_card (c.span_sub x)
  rw [card_image_of_injective _ c.inj,card_powerset,c.connected.cycle_size hx,
    Nat.pow_le_pow_iff_right (by decide : 1<2)] at h
  have := c.connected.min_edges hx
  omega

theorem exact_iff (hx : x ∈ V) :
    A.card+V.card=E.card+1 ↔ ∀ F ∈ G.cycles V E x, ∃ S ⊆ A, rim S=F := by
  have he : (A.powerset.image rim).card = 2^A.card := by
    rw [card_image_of_injective _ c.inj,card_powerset]
  constructor
  · intro big F hF
    have eq : G.cycles V E x = A.powerset.image rim := by
      symm
      refine eq_of_subset_of_card_le (c.span_sub x) ?_
      rw [he,c.connected.cycle_size hx,Nat.pow_le_pow_iff_right (by decide : 1<2)]
      omega
    rw [eq,mem_image] at hF
    obtain ⟨S,m,t⟩ := hF
    exact ⟨S,mem_powerset.mp m,t⟩
  · intro h
    have sub : G.cycles V E x ⊆ A.powerset.image rim := by
      intro F m
      obtain ⟨S,a,q⟩ := h F m
      exact mem_image.mpr ⟨S,mem_powerset.mpr a,q⟩
    have big := card_le_card sub
    rw [he,c.connected.cycle_size hx,Nat.pow_le_pow_iff_right (by decide : 1<2)] at big
    have := c.bound
    omega
end Complex
end Hex.Net
