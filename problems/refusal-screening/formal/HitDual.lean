import PairBlock
/-! Families preserving all tests with at most b points. A union of minimal
transversals of size at most b+1 is bounded by the first-side ground set of
an ordinary system with witnesses of size b. The converse holds on the same
universe, without padding. -/
namespace Screening.Hits
open Finset Screening.Pairs
variable {α : Type} [LinearOrder α]
variable {H G : Fam α} {S B : Finset α} {x : α} {d b k : ℕ}

def Meets (H : Fam α) (S : Finset α) := ∀ e ∈ H, ∃ x ∈ e, x ∈ S

def MinimalHit (H : Fam α) (S : Finset α) :=
  Meets H S ∧ ∀ x ∈ S, ¬Meets H (S.erase x)

def appears (H : Fam α) (k : ℕ) (x : α) :=
  ∃ S : Finset α, MinimalHit H S ∧ S.card ≤ k ∧ x ∈ S

def supp (G : Fam α) := G.biUnion id

def Ranked (H : Fam α) (d : ℕ) := ∀ e ∈ H, e.card ≤ d

def Tagged (G : Fam α) (b : ℕ) :=
  ∀ e ∈ G, ∃ B : Finset α, B.card ≤ b ∧ Disjoint e B ∧ Meets (G.erase e) B

def Keeps (G H : Fam α) (b : ℕ) :=
  G ⊆ H ∧ ∀ S : Finset α, S.card ≤ b → Meets G S → Meets H S

omit [LinearOrder α] in
lemma Meets.up (h : Meets H S) (a : S ⊆ B) : Meets H B := by
  intro e m
  obtain ⟨x,u,p⟩ := h e m
  exact ⟨x,u,a p⟩

omit [LinearOrder α] in
lemma Meets.down (h : Meets H S) (a : G ⊆ H) : Meets G S :=
  fun e m => h e (a m)

theorem thin (H : Fam α) (b : ℕ) : ∃ G : Fam α, Keeps G H b ∧ Tagged G b := by
  classical
  let A := H.powerset.filter (fun G => Keeps G H b)
  have ok : ∀ G, G ∈ A ↔ Keeps G H b := by
    intro G
    exact ⟨fun x => (mem_filter.mp x).2,fun t => mem_filter.mpr ⟨mem_powerset.mpr t.1,t⟩⟩
  obtain ⟨G,m,sm⟩ := A.exists_min_image card
    ⟨H,(ok H).mpr ⟨Subset.rfl,fun _ _ h => h⟩⟩
  have kh := (ok G).mp m
  refine ⟨G,kh,?_⟩
  intro e em
  have bad : ¬Keeps (G.erase e) H b := by
    intro p
    exact (card_erase_lt_of_mem em).not_ge (sm _ ((ok _).mpr p))
  have get : ∃ S : Finset α, S.card ≤ b ∧ Meets (G.erase e) S ∧ ¬Meets H S := by
    by_contra! u
    exact bad ⟨(erase_subset _ _).trans kh.1,fun S a g => u S a g⟩
  obtain ⟨B,small,i,j⟩ := get
  refine ⟨B,small,?_,i⟩
  refine disjoint_left.mpr fun v ve vb => ?_
  apply j
  apply kh.2 B small
  intro f fm
  by_cases a : f=e
  · exact ⟨v,a.symm ▸ ve,vb⟩
  · exact i f (mem_erase.mpr ⟨a,fm⟩)

theorem keepMinimal (g : Keeps G H b) (h : MinimalHit H S) (c : S.card ≤ b+1) :
    MinimalHit G S := by
  refine ⟨h.1.down g.1,fun x xm a => h.2 x xm (g.2 _ ?_ a)⟩
  rw [card_erase_of_mem xm];omega

theorem privateEdge (h : MinimalHit H S) (xm : x ∈ S) :
    ∃ e ∈ H, x ∈ e ∧ Disjoint (e.erase x) S := by
  have f := h.2 x xm
  unfold Meets at f
  push Not at f
  obtain ⟨e,em,u⟩ := f
  obtain ⟨y,ye,ys⟩ := h.1 e em
  have yx : y=x := by
    by_contra w
    exact u y ye (mem_erase.mpr ⟨w,ys⟩)
  refine ⟨e,em,yx ▸ ye,disjoint_left.mpr fun z a b => ?_⟩
  exact u z (mem_erase.mp a).2 (mem_erase.mpr ⟨(mem_erase.mp a).1,b⟩)

theorem trim (h : Meets H S) : ∃ T ⊆ S, MinimalHit H T := by
  classical
  let A := S.powerset.filter (Meets H)
  obtain ⟨T,p,u⟩ := A.exists_min_image card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp p).1
  refine ⟨T,sub,(mem_filter.mp p).2,fun x m a => ?_⟩
  exact (card_erase_lt_of_mem m).not_ge (u _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),a⟩))

theorem onto (t : Tagged G b) (m : x ∈ supp G) : appears G (b+1) x := by
  obtain ⟨e,em,xm⟩ := mem_biUnion.mp m
  change x ∈ e at xm
  obtain ⟨B,bc,dis,h⟩ := t e em
  have a : Meets G (insert x B) := by
    intro f fm
    by_cases p : f=e
    · exact ⟨x,p.symm ▸ xm,mem_insert_self ..⟩
    · exact (h.up (subset_insert _ _)) f (mem_erase.mpr ⟨p,fm⟩)
  obtain ⟨S,sub,mi⟩ := trim a
  obtain ⟨y,u,ys⟩ := mi.1 _ em
  have yx := (mem_insert.mp (sub ys)).resolve_right (disjoint_left.mp dis u)
  exact ⟨S,mi,(card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ bc)),yx ▸ ys⟩

noncomputable def unionMin [Fintype α] (H : Fam α) (k : ℕ) : Finset α := by
  classical
  exact univ.filter (appears H k)

@[simp] lemma mem_unionMin [Fintype α] :
    x ∈ unionMin H k ↔ appears H k x := by classical simp [unionMin]

theorem keepSupp [Fintype α] (g : Keeps G H b) : unionMin H (b+1) ⊆ supp G := by
  intro v m
  obtain ⟨S,h,c,y⟩ := mem_unionMin.mp m
  obtain ⟨e,p,u,_⟩ := privateEdge (keepMinimal g h c) y
  exact mem_biUnion.mpr ⟨e,p,u⟩

theorem identity [Fintype α] (d b M : ℕ) :
    (∀ H : Fam α, Ranked H d → (unionMin H (b+1)).card ≤ M) ↔
    (∀ G : Fam α, Ranked G d → Tagged G b → (supp G).card ≤ M) := by
  constructor
  · intro p G r t
    exact le_trans (card_le_card (show supp G ⊆ unionMin G (b+1) from
      fun _ h => mem_unionMin.mpr (onto t h))) (p G r)
  · intro p H r
    obtain ⟨G,c,t⟩ := thin H b
    exact le_trans (card_le_card (keepSupp c)) (p G (fun _ m => r _ (c.1 m)) t)

end Screening.Hits
