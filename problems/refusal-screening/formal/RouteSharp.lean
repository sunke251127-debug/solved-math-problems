import RouteDisjoint
import RouteBound

/-! Upper bounds for all finite networks. No packing is assumed. -/
namespace Screening.Layers
open Finset Seat
variable {ι σ : Type} {V : Finset ι} {P : ι → Seat → σ}
  {D : Net σ} {T N U A : Finset σ} {a b c e d : σ} {i j : ι} {w : ι → Seat}
  {Z : σ → ι → Seat} {B : ι → Seat} {l : Seat} {K : ℕ}

variable {t : ℕ}

def Minimum (D : Net σ) (t : ℕ) := Floors D t ∧ ∃ T, Blocks D T ∧ T.card = t

theorem Pack.minimum (h : Pack D V P) (m : Blocks D T) (eq : T.card = V.card) :
    Minimum D V.card := by
  classical
  exact ⟨fun _ => h.min_le, T,m,eq⟩

variable [Fintype σ] [DecidableEq σ]

noncomputable def votes (D : Net σ) (K : ℕ) : Finset σ := by
  classical
  exact univ.filter (Pivotal D K)

theorem mem_votes : e ∈ votes D K ↔ Pivotal D K e := by
  classical
  simp [votes]

theorem Minimum.zero (h : Minimum D t) : (votes D t).card ≤ 3*t := by
  obtain ⟨V,P,v,p⟩ := h.1.pack
  obtain ⟨T,m,eq⟩ := h.2
  have w := p.min_le m
  have z : t = V.card := by omega
  rw [z]
  exact p.zero (fun _ u => mem_votes.mp u)

theorem Minimum.one (h : Minimum D t) :
    (votes D (t+1)).card ≤ max (5*t) (4*t+t^2/4) := by
  obtain ⟨V,P,v,p⟩ := h.1.pack
  obtain ⟨T,m,eq⟩ := h.2
  have w := p.min_le m
  have z : t = V.card := by omega
  rw [z]
  exact p.one m (by omega) (fun _ u => mem_votes.mp u)

omit [Fintype σ] in
theorem Pivotal.mono {J : ℕ} (h : Pivotal D K e) (a : K ≤ J) : Pivotal D J e := by
  obtain ⟨T,b,m,n⟩ := h
  exact ⟨T,b.trans a,m,n⟩

omit [Fintype σ] in
theorem pivotal_of (r : D.route a b c) (u : Blocks D T) (s : T.card ≤ K)
    (l : a = e ∨ a ∉ T) (m : b = e ∨ b ∉ T) (v : c = e ∨ c ∉ T) :
    Pivotal D K e := by
  have z (x) (q : x = e ∨ x ∉ T) : x ∉ T.erase e := by
    intro h
    obtain ⟨ne,p⟩ := mem_erase.mp h
    exact (q.resolve_left ne) p
  exact ⟨T,s,u,fun h => (h r).elim (z _ l) (fun w => w.elim (z _ m) (z _ v))⟩

theorem all_vote (h : ∀ e, Pivotal D K e) : (votes D K).card = Fintype.card σ := by
  have eq : votes D K = univ := eq_univ_of_forall (fun e => mem_votes.mpr (h e))
  rw [eq,card_univ]

end Screening.Layers
