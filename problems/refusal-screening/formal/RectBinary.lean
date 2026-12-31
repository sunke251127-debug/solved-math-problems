import RectSys
/-! Finite binary demands with disjoint success and failure supporters. -/
namespace Screening.Rect
abbrev Dem := F × F

def Hit (d : Dem) (P R : F) : Prop :=
  (∃ x ∈ d.1, x ∈ P) ∨ (∃ x ∈ d.2, x ∈ R)

def Binary (L : F) (A : Test) :=
  ∃ D : Finset Dem, (∀ d ∈ D, d.1 ⊆ L ∧ d.2 ⊆ L ∧ Disjoint d.1 d.2) ∧
    ∀ P R, A P R ↔ ∀ d ∈ D, Hit d P R

def mix (x : ℕ) (Y Z : Test) : Test := fun P N =>
    (x ∈ N ∨ Y P N) ∧ (x ∈ P ∨ Z P N)

variable {A Y Z : Test} {L U V Q P R : F} {x : ℕ}

theorem Binary.law (b : Binary L A) : Law A := by
  obtain ⟨D,d,e⟩ := b
  constructor
  · intro P R X T u v h
    rw [e] at h ⊢
    intro z hz
    rcases h z hz with ⟨x,m,n⟩ | ⟨x,m,n⟩
    · exact Or.inl ⟨x,m,u n⟩
    · exact Or.inr ⟨x,m,v n⟩
  · intro P R x h k
    rw [e] at h k ⊢
    intro z hz
    have sep := Finset.disjoint_left.mp (d _ hz).2.2
    have a := h _ hz
    have c := k _ hz
    unfold Hit at a c ⊢
    grind

theorem Binary.only (b : Binary L A) (w : A P R) : A (P ∩ L) (R ∩ L) := by
  obtain ⟨D,d,e⟩ := b
  rw [e] at w ⊢
  intro z hz
  rcases w z hz with ⟨x,m,n⟩ | ⟨x,m,n⟩
  · exact Or.inl ⟨x,m,Finset.mem_inter.mpr ⟨n,(d z hz).1 m⟩⟩
  · exact Or.inr ⟨x,m,Finset.mem_inter.mpr ⟨n,(d z hz).2.1 m⟩⟩

theorem binaryBase (L : F) : Binary L (fun P _ => L ⊆ P) := by
  refine ⟨L.image (fun x => (({x} : F),(∅ : F))),?_,?_⟩
  · simp
  · intro P R
    simp [Hit,Finset.subset_iff]

theorem binaryMix (y : Binary U Y) (z : Binary V Z) (u : x ∉ U) (v : x ∉ V) :
    Binary (insert x (U ∪ V)) (mix x Y Z) := by
  obtain ⟨D,d,dy⟩ := y
  obtain ⟨E,e,ez⟩ := z
  let plusN := fun a : Dem => (a.1,insert x a.2)
  let plusY := fun a : Dem => (insert x a.1,a.2)
  refine ⟨D.image plusN ∪ E.image plusY,?_,?_⟩
  · intro a h
    rcases Finset.mem_union.mp h with l|r
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp l
      obtain ⟨f,g,sep⟩ := d _ hb
      simp only [plusN,Finset.disjoint_left] at sep ⊢
      grind
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp r
      obtain ⟨f,g,sep⟩ := e _ hb
      simp only [plusY,Finset.disjoint_left] at sep ⊢
      grind
  · intro P R
    have ly (a : Dem) : Hit (plusN a) P R ↔ x ∈ R ∨ Hit a P R := by
      unfold Hit plusN
      simp only [Finset.mem_insert]
      grind
    have lz (a : Dem) : Hit (plusY a) P R ↔ x ∈ P ∨ Hit a P R := by
      unfold Hit plusY
      simp only [Finset.mem_insert]
      grind
    simp only [mix,dy,ez,Finset.forall_mem_union,Finset.forall_mem_image,ly,lz]
    by_cases n : x ∈ R <;> by_cases p : x ∈ P <;> simp [n,p]

theorem binarySplit (y : Binary U Y) (z : Binary V Z)
    (u : x ∉ U) (v : x ∉ V) (s : Disjoint U V) : Split x U V (mix x Y Z) Y Z := by
  refine ⟨u,v,s,?_⟩
  intro P N w
  exact ⟨w.1.imp_right y.only,w.2.imp_right z.only⟩

end Screening.Rect
