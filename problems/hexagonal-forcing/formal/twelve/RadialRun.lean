import RadialTile

/-! Add any number of 35-cell pieces independently at each of a list of oriented endpoints. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial

open ThreeArms (rise rise_branch)
variable {A B : Finset Pt} {k : ℕ} {g h : Pose} {G : List Pose}

theorem repeatable (n : ℕ) :
    BranchCredit socket (column tile pitch n) true (4*n) ∧
      (column tile pitch n).card=35*n := by
  induction n with
  | zero => simpa [column] using RootPair.empty_arm
  | succ n ih =>
    have u := rise_branch pitch ih.1
    have s := RepeatTile.clear.gap n
    rw [← lift_column] at s
    have d : Disjoint tile (rise pitch (column tile pitch n)) :=
      (disjoint_patch u.clear s).mono_left subset_union_right
    have e : (rise pitch (column tile pitch n)).card=35*n := by
      unfold rise
      rw [card_image_of_injective _ (add_right_injective pitch),ih.2]
    rw [column,show 4*(n+1)=4+4*n by omega]
    refine ⟨RepeatTile.renew.join u s,?_⟩
    rw [card_union_of_disjoint d,e,RepeatTile.count]
    omega

def outlet (g : Pose) : Plug := ⟨socket.image g.map,tint g.turn⟩
def head (g : Pose) := tile.image g.map
def stride (g : Pose) := tipStep g pitch
def ray (g : Pose) := column (head g) (stride g)

theorem ray_map (g : Pose) (n : ℕ) : (column tile pitch n).image g.map=ray g n :=
  carry_column _ _

theorem arm_credit (g : Pose) (n : ℕ) :
    BranchCredit (outlet g).area (ray g n) (outlet g).bit (4*n) := by
  have t := g.chart.branch_map (repeatable n).1
  rw [funext g.action,ray_map,show recolour (!tint g.turn) true=tint g.turn by
    simp [recolour]] at t
  exact t

theorem ray_size (g : Pose) (n : ℕ) : (ray g n).card=35*n := by
  rw [← ray_map,card_image_of_injective _ g.injective,(repeatable n).2]

structure Plan (A : Finset Pt) (G : List Pose) (k : ℕ) : Prop where
  credit : Stand A (G.map outlet) k
  size : A.card=H k
  lower : 3≤k
  clear : ∀ g ∈ G, ∀ n, Apart (A \ (outlet g).area) (ray g n)
  pair : G.Pairwise fun g h => Apart (outlet g).area (outlet h).area ∧
    ∀ n m, Apart (ray g n) (ray h m)

theorem Plan.build (cert : Stand A (G.map outlet) k) (size : A.card=H k) (lower : 3≤k)
    (clear : ∀ g ∈ G, Clear (A \ (outlet g).area) (head g) (stride g))
    (pairs : G.Pairwise fun g h => Apart (outlet g).area (outlet h).area ∧
      Screen (head g) (stride g) (head h) (stride h)) : Plan A G k := by
  refine ⟨cert,size,lower,fun g m => (clear g m).gap,?_⟩
  exact pairs.imp (fun e => ⟨e.1,e.2.gap⟩)

theorem Plan.next (c : Plan A (g::G) k) (n : ℕ) :
    Plan (A ∪ ray g n) G (k+4*n) := by
  have gap := c.clear g List.mem_cons_self n
  have z := arm_credit g n
  have pp := List.pairwise_cons.mp c.pair
  have site : ∀ y ∈ G.map outlet, Apart (outlet g).area y.area := by
    intro y t
    obtain ⟨h,m,rfl⟩ := List.mem_map.mp t
    exact (pp.1 _ m).1
  have atg : Stand A (outlet g :: G.map outlet) k := c.credit
  have l := c.lower
  refine ⟨atg.add z gap site,?_,by omega,?_,pp.2⟩
  · rw [card_union_of_disjoint (disjoint_patch z.clear gap),c.size,ray_size,
      (main_result.2.2 _ l).1,(main_result.2.2 _ (by omega)).1]
    omega
  intro h t m
  have v := c.clear h (List.mem_cons_of_mem _ t) m
  have w := (pp.1 h t).2 n m
  apply (v.symm.add w.symm).symm.sub
  intro u b
  obtain ⟨p,q⟩ := mem_sdiff.mp b
  exact mem_union.mpr ((mem_union.mp p).imp_left (fun y => mem_sdiff.mpr ⟨y,q⟩))

theorem Plan.opt (c : Plan A G k) : Optimal A k := by
  induction G with
  | nil => exact c.credit.end_at (by have := c.lower;omega) c.size
  | cons g G ih =>
    have v := c.next 0
    simp only [ray,column,union_empty,Nat.mul_zero,Nat.add_zero] at v
    exact ih v

abbrev Growth := List (Pose × ℕ)

def garden (A : Finset Pt) : Growth → Finset Pt
  | [] => A
  | (g,n)::E => garden (A ∪ ray g n) E

def volume (E : Growth) := (E.map Prod.snd).sum

theorem Plan.finish {E : Growth} (c : Plan A (E.map Prod.fst) k) :
    Optimal (garden A E) (k+4*volume E) := by
  induction E generalizing A k with
  | nil => simpa [garden,volume] using c.opt
  | cons pair E ih =>
    rcases pair with ⟨g,n⟩
    have y := ih (c.next n)
    have v : volume ((g,n)::E)=n+volume E := by simp [volume]
    rwa [garden,v,show k+4*(n+volume E)=k+4*n+4*volume E by omega]

end Radial
end Hex.Honey
