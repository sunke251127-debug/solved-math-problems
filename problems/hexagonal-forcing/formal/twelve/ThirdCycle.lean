import DirectMotion

/-! Three-cycles on a finite set. Fixed objects must have weights
divisible by three. Nonfixed objects are removed in threes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {α : Type} {f : α → α} {X : Finset α}

def ThirdAction (f : α → α) : Prop := ∀ a, f (f (f a))=a

namespace ThirdAction

theorem inj (p : ThirdAction f) : Function.Injective f := by
  intro x y h
  rw [← p x,← p y,h]

theorem sum_three (p : ThirdAction f) (v : α → ℕ) (s : ∀ i ∈ X, f i ∈ X)
    (w : ∀ i ∈ X, v (f i)=v i) (u : ∀ i ∈ X, f i=i → 3 ∣ v i) :
    3 ∣ ∑ i ∈ X, v i := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases a : ∀ i ∈ X, f i=i
    · exact dvd_sum fun i q => u i q (a i q)
    push Not at a
    obtain ⟨x,r,n⟩ := a
    let Y : Finset α := {x,f x,f (f x)}
    have b : f x ≠ f (f x) := fun e => n (p.inj e).symm
    have c : x ≠ f (f x) := fun e => n ((congrArg f e).trans (p x))
    have e : x ∈ Y := by simp [Y]
    have sub : Y ⊆ X := insert_subset r
      (insert_subset (s x r) (singleton_subset_iff.mpr (s _ (s x r))))
    have clear : ∀ i ∈ X \ Y, f i ∈ X \ Y := by
      intro i h
      obtain ⟨l,m⟩ := mem_sdiff.mp h
      refine mem_sdiff.mpr ⟨s _ l,fun z => m ?_⟩
      have keep (i) (h : i ∈ Y) : f i ∈ Y := by
        simp only [Y,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> simp [Y,p _]
      exact p i ▸ keep _ (keep _ z)
    have lt : X \ Y ⊂ X :=
      ⟨sdiff_subset,fun q => (mem_sdiff.mp (q r)).2 e⟩
    have d := ih _ lt clear (fun i h => w i (mem_sdiff.mp h).1)
      (fun i h => u i (mem_sdiff.mp h).1)
    have g : 3 ∣ ∑ i ∈ Y, v i := by
      rw [show Y={x,f x,f (f x)} from rfl,sum_insert (by simp [n.symm,c]),
        sum_insert (by simp [b]),sum_singleton,w _ (s _ r),w x r]
      omega
    rw [← sum_sdiff sub]
    exact dvd_add d g

theorem card_three (p : ThirdAction f) (s : ∀ i ∈ X, f i ∈ X)
    (n : ∀ i ∈ X, f i≠i) : 3 ∣ X.card := by
  simpa using p.sum_three (fun _ => 1) s (fun _ _ => rfl)
    (fun i m h => (n i m h).elim)

end ThirdAction

def Triangular (g : Pose) := g.mirror=false ∧ (g.turn=2 ∨ g.turn=4)
def Threefold (A : Finset Pt) := ∃ g : Pose, Triangular g ∧ A=A.image g.map

namespace Triangular
variable {g : Pose}

theorem cycles (h : Triangular g) : ThirdAction g.map := by
  obtain ⟨t,d⟩ := h
  intro x
  rcases d with d|d <;> simp [Pose.map,t,d,Chart.rot,Prod.ext_iff] <;> omega

theorem unique (h : Triangular g) {p q : Pt} (e : g.map p=p) (u : g.map q=q) : p=q := by
  obtain ⟨t,d⟩ := h
  rcases d with d|d <;> simp [Pose.map,t,d,Chart.rot,Prod.ext_iff] at e u ⊢ <;> omega

theorem no_pair (h : Triangular g) {S : Finset Pt} (a : S.card=2)
    (e : ∀ x ∈ S, g.map x ∈ S) : False := by
  obtain ⟨p,q,n,rfl⟩ := card_eq_two.mp a
  have x := e p (by simp)
  have y := e q (by simp)
  simp only [mem_insert,mem_singleton] at x y
  rcases x with x|x <;> rcases y with y|y
  · exact n (h.cycles.inj (x.trans y.symm))
  · exact n (h.unique x y)
  · have z := h.cycles p
    rw [x,y,x] at z
    exact n z.symm
  exact n (h.cycles.inj (x.trans y.symm))

end Triangular
end Hex.Honey
