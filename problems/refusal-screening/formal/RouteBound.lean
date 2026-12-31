import RoutePair

/-! From arbitrary pivotal witnesses in a network with a matched
packing/cut certificate to the sharp bound. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

variable [DecidableEq σ]

theorem Rows.light (h : Rows D V P A B Z) (base : b ∈ pick V P B)
    (missed : b ∉ pick V P (Z e)) (u : a ∉ core V P) (v : c ∉ core V P)
    (force : ∀ d ∈ A, a ∈ insert d (pick V P (Z d)) ∨
      b ∈ insert d (pick V P (Z d)) ∨ c ∈ insert d (pick V P (Z d))) :
    ∃ i ∈ V, Z e i ≠ B i ∧ (changes A B Z i).card ≤ 2 := by
  obtain ⟨i,m,p⟩ := mem_image.mp base
  exact ⟨i,m,h.sparse m p.symm missed u v force⟩

theorem Rows.valid (h : Rows D V P A B Z) : Valid V A B Z := by
  intro e m
  obtain ⟨a,b,c,r,u,v,w⟩ := miss (h.without e m)
  obtain ⟨l,k,q⟩ := D.valid r
  have hit := h.base r
  have bad := h.avoid m r u v w
  have sub : pick V P B ⊆ core V P := pick_core B
  have sep (x) (z : x ∈ core V P) : x ≠ e := fun t => h.out e m (t ▸ z)
  by_cases ha : a ∈ core V P
  · by_cases hb : b ∈ core V P
    · have hc := (bad.resolve_left (sep a ha)).resolve_left (sep b hb)
      obtain ⟨i,mi,rfl⟩ := h.pack.locate ha l
      obtain ⟨j,mj,rfl⟩ := h.pack.locate hb k
      subst c
      exact .inl ⟨j,mj,h.at_right m mi mj r u v⟩
    by_cases hc : c ∈ core V P
    · have eq := (bad.resolve_left (sep a ha)).resolve_right (sep c hc)
      obtain ⟨i,mi,rfl⟩ := h.pack.locate ha l
      obtain ⟨j,mj,rfl⟩ := h.pack.locate hc q
      subst b
      rcases h.at_middle m mi mj r u w with s|t
      · exact .inl ⟨i,mi,s⟩
      exact .inr (.inl ⟨i,mi,j,mj,t⟩)
    have p := hit.resolve_right (not_or.mpr ⟨fun t => hb (sub t),fun t => hc (sub t)⟩)
    refine .inr (.inr (h.light p u hb hc ?_))
    intro d n
    rcases h.withRow d n r with t|t|t
    · exact .inr (.inl t)
    · exact .inl t
    exact .inr (.inr t)
  have hit' := hit.resolve_left (fun t => ha (sub t))
  by_cases hb : b ∈ core V P
  · by_cases hc : c ∈ core V P
    · have eq := bad.resolve_right (not_or.mpr ⟨sep b hb,sep c hc⟩)
      obtain ⟨i,mi,rfl⟩ := h.pack.locate hb k
      obtain ⟨j,mj,rfl⟩ := h.pack.locate hc q
      subst a
      exact .inl ⟨i,mi,h.at_left m mi mj r v w⟩
    have p := hit'.resolve_right (fun t => hc (sub t))
    exact .inr (.inr (h.light p v ha hc (fun d n => h.withRow d n r)))
  have p := hit'.resolve_left (fun t => hb (sub t))
  refine .inr (.inr (h.light p w ha hb ?_))
  intro d n
  rcases h.withRow d n r with t|t|t
  · exact .inl t
  · exact .inr (.inr t)
  exact .inr (.inl t)

def target (t : ℕ) := max (5*t) (4*t+t^2/4)

theorem Pack.zero (h : Pack D V P) (a : ∀ e ∈ U, Pivotal D V.card e) :
    U.card ≤ 3*V.card := by
  refine (card_le_card ?_).trans (core_size V P)
  intro e m
  obtain ⟨N,b,t,_,u⟩ := (a e m).witness
  obtain ⟨w,rfl⟩ := h.fit t b
  exact pick_core w u

theorem Pack.one (h : Pack D V P) (t : Blocks D T) (b : T.card ≤ V.card)
    (a : ∀ e ∈ U, Pivotal D (V.card+1) e) : U.card ≤ target V.card := by
  obtain ⟨B,Z,k⟩ := h.rows (A := U \ core V P) t b (fun e m => a e (mem_sdiff.mp m).1)
    (fun _ m => (mem_sdiff.mp m).2)
  have u := k.valid.bound
  have v := core_size V P
  have sub : U ⊆ (U \ core V P) ∪ core V P := by
    intro e m
    by_cases q : e ∈ core V P
    · exact mem_union.mpr (.inr q)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨m,q⟩))
  have c := (card_le_card sub).trans (card_union_le _ _)
  unfold target
  omega

end Screening.Layers
