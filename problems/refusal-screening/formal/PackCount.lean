import PackWalk

/-! The distinct moving vertices attached to all missed faces are
counted in the original packing, in which each has degree at most one. -/
namespace Screening.Packing
open Finset Screening.Pairs Screening.Hits
open scoped Classical
variable {α : Type} [LinearOrder α] {G O : Fam α}
  {W N P : Finset α} {w x : α} {k c : ℕ}

def missed (G : Fam α) (W N : Finset α) : Fam α :=
  ((G.filter (fun e => ¬ Disjoint e W)).image (fun e => e \ W)).filter
    (fun S => Disjoint S N)

theorem missed_mem :
    P ∈ missed G W N ↔ (∃ e ∈ G, ¬Disjoint e W ∧ e \ W=P) ∧ Disjoint P N := by
  simp only [missed,mem_filter,mem_image,and_assoc]

theorem Base.faces (b : Base G O w k c) (e : Finset α) (g : e ∈ G)
    (n : ¬Disjoint e (moving G O w k)) :
    (e \ moving G O w k).card=k ∧ (cone O (e \ moving G O w k)).card=c ∧
      ∀ f ∈ cone O (e \ moving G O w k),
        ∃ y ∈ moving G O w k, y ∉ e \ moving G O w k ∧ f=insert y (e \ moving G O w k) := by
  obtain ⟨x,u,m⟩ := not_disjoint_iff.mp n
  obtain ⟨A,r⟩ := (mem_filter.mp m).2
  have sz : (e.erase x).card=k := by rw [card_erase_of_mem u,b.sizes e g];omega
  have mem : insert x (e.erase x) ∈ G := by rw [insert_erase u];exact g
  obtain ⟨h,f,q⟩ := b.active r sz mem
  have eq : e \ moving G O w k = e.erase x := by
    apply Subset.antisymm
    · intro y v
      obtain ⟨a,p⟩ := mem_sdiff.mp v
      exact mem_erase.mpr ⟨fun same => p (same.symm ▸ m),a⟩
    · intro y v
      exact mem_sdiff.mpr ⟨(mem_erase.mp v).2,f _ v⟩
  rw [eq]
  exact ⟨sz,h,q⟩

def petals (O : Fam α) (P : Finset α) :=
  (supp (cone O P)) \ P

theorem Base.petal_size (b : Base G O w k c) (m : P ∈ missed G (moving G O w k) N) :
    P.card=k ∧ c≤(petals O P).card ∧
    ∀ v ∈ petals O P, v ∈ moving G O w k ∧ insert v P ∈ O := by
  obtain ⟨⟨e,g,u,rfl⟩,_⟩ := missed_mem.mp m
  let S := e \ moving G O w k
  obtain ⟨sz,count,each⟩ := b.faces e g u
  have get : ∀ v ∈ petals O S, v ∈ moving G O w k ∧ insert v S ∈ O := by
    intro v p
    obtain ⟨a,n⟩ := mem_sdiff.mp p
    obtain ⟨f,fm,x⟩ := mem_support.mp a
    obtain ⟨y,ym,_,eq⟩ := each f fm
    rw [eq] at x
    have ev := (mem_insert.mp x).resolve_right n
    subst v
    exact ⟨ym,eq ▸ (mem_cone.mp fm).1⟩
  refine ⟨sz,?_,get⟩
  have s : cone O S ⊆ (petals O S).image (fun y => insert y S) := by
    intro f p
    obtain ⟨y,_,n,eq⟩ := each f p
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_support.mpr ⟨f,p,?_⟩,n⟩,eq.symm⟩
    rw [eq];exact mem_insert_self ..
  exact count.ge.trans ((card_le_card s).trans card_image_le)

theorem Base.private_petal (b : Base G O w k c) (p : P ∈ missed G (moving G O w k) N)
    {Q : Finset α} (q : Q ∈ missed G (moving G O w k) N) (ne : P≠Q) :
    Disjoint (petals O P) (petals O Q) := by
  refine disjoint_left.mpr fun v a u => ?_
  obtain ⟨wm,ip⟩ := (b.petal_size p).2.2 _ a
  obtain ⟨_,iq⟩ := (b.petal_size q).2.2 _ u
  have id : insert v P ≠ insert v Q := by
    intro h
    have eq := congrArg (fun e : Finset α => e.erase v) h
    dsimp at eq
    rw [erase_insert (mem_sdiff.mp a).2,erase_insert (mem_sdiff.mp u).2] at eq
    exact ne eq
  have s : ({insert v P,insert v Q} : Fam α) ⊆ cone O {v} :=
    insert_subset (mem_cone.mpr ⟨ip,singleton_subset_iff.mpr (mem_insert_self ..)⟩)
      (singleton_subset_iff.mpr (mem_cone.mpr ⟨iq,singleton_subset_iff.mpr (mem_insert_self ..)⟩))
  have ub := (card_le_card s).trans (b.low wm)
  simp [id] at ub

theorem Base.lower (b : Base G O w k c) (hit : Meets G N) (win : w ∈ N) :
    (missed G (moving G O w k) N).card*c + 1 ≤ (N ∩ moving G O w k).card := by
  let D := missed G (moving G O w k) N
  let U := D.biUnion (petals O)
  have l : D.card*c ≤ U.card := by
    have dis : (D : Set (Finset α)).PairwiseDisjoint (petals O) :=
      fun _ m _ h e => b.private_petal m h e
    unfold U
    rw [card_biUnion dis]
    simpa only [sum_const,Nat.nsmul_eq_mul] using
      (sum_le_sum (s:=D) (f:=fun _ => c) (g:=fun P => (petals O P).card)
        (fun P m => (b.petal_size m).2.1))
  have sub : U ⊆ (N ∩ moving G O w k).erase w := by
    intro v m
    obtain ⟨P,p,a⟩ := mem_biUnion.mp m
    obtain ⟨vm,ip⟩ := (b.petal_size p).2.2 v a
    have n : v≠w := by
      intro h
      exact b.fresh (mem_support.mpr ⟨_,ip,mem_insert.mpr (Or.inl h.symm)⟩)
    obtain ⟨y,u,r⟩ := hit _ (b.best.sub ip)
    have eq := (mem_insert.mp u).resolve_right
      (fun t => disjoint_left.mp (missed_mem.mp p).2 t r)
    exact mem_erase.mpr ⟨n,mem_inter.mpr ⟨eq ▸ r,vm⟩⟩
  have a := l.trans (card_le_card sub)
  exact (Nat.succ_le_succ a).trans (card_erase_add_one (mem_inter.mpr ⟨win,b.begin_at⟩)).le

end Screening.Packing
