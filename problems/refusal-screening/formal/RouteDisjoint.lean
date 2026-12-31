import RouteHall

/-! Extract vertex-disjoint routes from the matching. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

variable {C : Finset σ} {t q : ℕ} {f : σ → σ ⊕ Fin q}

theorem hop.start (k : D.col a ≠ middle) (m : hop D a b) : ∃ c, D.route a b c := by
  rcases m with m|m|⟨x,m⟩
  · exact (k m.1).elim
  · exact m
  exact (k (D.valid m).2.1).elim

theorem hop.finish (k : D.col b = middle) (m : hop D b c) (n : b ≠ c) :
    ∃ a, D.route a b c := by
  rcases m with m|⟨d,m⟩|m
  · exact (n m.2.symm).elim
  · have w := (D.valid m).1
    simp [k] at w
  exact m

theorem Ends.link (h : Ends D C) (u : Function.Injective f) (v : ∀ x, allow D q x (f x))
    (k : a ∈ C) (l : f a = .inl b) :
    ∃ c, f b = .inl c ∧ D.route a b c := by
  have x := v a
  rw [l] at x
  obtain ⟨d,m⟩ := hop.start ((h a).mp k) x
  have col := (D.valid m).2.1
  have y := v b
  cases z : f b with
  | inr i =>
    rw [z] at y
    exact (y col).elim
  | inl c =>
    rw [z] at y
    have n : b ≠ c := by
      intro eq
      subst c
      have p := u (l.trans z.symm)
      exact (h _).mp k (p.symm ▸ col)
    obtain ⟨a',m'⟩ := hop.finish col y n
    exact ⟨c,rfl,D.join m m'⟩

theorem Pack.make (path : ∀ i ∈ V, D.route (P i left) (P i middle) (P i right))
    (inj : ∀ i ∈ V, ∀ j ∈ V, ∀ l, P i l = P j l → i = j) : Pack D V P := by
  have col (i) (m : i ∈ V) (l : Seat) : D.col (P i l) = l := by
    have d := D.valid (path i m)
    cases l
    · exact d.1
    · exact d.2.1
    exact d.2.2
  refine ⟨path,?_⟩
  intro i mi j mj l k eq
  have z := congrArg D.col eq
  rw [col i mi, col j mj] at z
  subst k
  exact inj _ mi _ mj _ eq

theorem Ends.routes (h : Ends D C) (u : Function.Injective f) (v : ∀ x, allow D q x (f x))
    (eq : C.card = t+q) :
    ∃ (V : Finset σ) (P : σ → Seat → σ), t ≤ V.card ∧ Pack D V P := by
  classical
  let V := C.filter fun a => ∃ b, f a = Sum.inl b
  have tbound : t ≤ V.card := by
    let T : Finset (σ ⊕ Fin q) := (univ : Finset (Fin q)).image Sum.inr
    have b : (C \ V).card ≤ T.card := by
      refine card_le_card_of_injOn f ?_ u.injOn
      intro a m
      obtain ⟨aC,n⟩ := mem_sdiff.mp m
      cases z : f a with
      | inl w => exact (n (mem_filter.mpr ⟨aC,w,z⟩)).elim
      | inr j => exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have ct : T.card = q := by
      unfold T
      rw [card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
    have sub : V ⊆ C := filter_subset _ _
    have p := card_sdiff_add_card_eq_card sub
    omega
  have get (a : σ) : ∃ b c, a ∈ V →
      f a = Sum.inl b ∧ f b = Sum.inl c ∧ D.route a b c := by
    by_cases m : a ∈ V
    · obtain ⟨i,b,l⟩ := mem_filter.mp m
      obtain ⟨c,s,r⟩ := h.link u v i l
      exact ⟨b,c,fun _ => ⟨l,s,r⟩⟩
    exact ⟨a,a,fun w => (m w).elim⟩
  choose b c prop using get
  let P : σ → Seat → σ := fun a l => match l with
    | .left => a
    | .middle => b a
    | .right => c a
  refine ⟨V,P,tbound,Pack.make (fun a m => (prop a m).2.2) ?_⟩
  intro i mi j mj l
  obtain ⟨p,q',_⟩ := prop i mi
  obtain ⟨s,y,_⟩ := prop j mj
  have mb : b i = b j → i = j := fun z => u (by rw [p,s,z])
  cases l
  · exact id
  · exact mb
  change c i = c j → i = j
  intro z
  exact mb (u (by rw [q',y,z]))

theorem Floors.pack [Fintype σ] (min : Floors D t) :
    ∃ (V : Finset σ) (P : σ → Seat → σ), t ≤ V.card ∧ Pack D V P := by
  classical
  let C := univ.filter fun x => D.col x ≠ middle
  have h : Ends D C := fun a => by simp [C]
  have eq : C.card = t+(C.card-t) := (Nat.add_sub_of_le (min _ h.cut)).symm
  obtain ⟨f,u,v⟩ := h.assign min eq
  exact h.routes u v eq

end Screening.Layers
