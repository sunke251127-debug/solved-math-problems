import Patterns.ThirdSharp
import Patterns.ScoreThreeSamples

/-!
# Exact pairs of first and optimal lengths

The four very large indices use the same tests as the small ones.
For each sample, two signs locate the first failure and two more
give the unique optimum throughout the band.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Axis ScoreTwo First LongPattern

variable {d : Track} {z : ℝ} {K : ℕ}

theorem step_index (hd : d.base = true) (hz : 0 < z) (i : ℕ)
    (hl : 0 < d.delta ↑(d.start+i) z) (hr : d.delta ↑(d.start+(i+1)) z < 0) :
    switch hd (i+1) < z ∧ z < switch hd i :=
  ⟨(switch_sign hd hz _).2.2.mp hr,(switch_sign hd hz _).1.mp hl⟩

theorem by_steps (hd : d.base = true) (hk : K = 2 ∨ K = 3) (hz : 0 < z) (i : ℕ)
    (hl : 0 < d.delta ↑(d.start+i) z) (hr : d.delta ↑(d.start+(i+1)) z < 0) (n : ℕ) :
    WinsAt d.param K n z ↔ n = d.minimumLength+(i+1) := by
  obtain ⟨ha,hb⟩ := step_index hd hz i hl hr
  exact unique_length hd hk ha (Or.inr hb) n

namespace Examples

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem five (hk : K = 2 ∨ K = 3) :
    Realizes 1 K 27 48 (5) := by
  intro l
  constructor
  · exact ScoreThree.at_five hk l
  apply by_steps (d := desc) rfl hk (by norm_num : (0:ℝ) < 5) 37
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem next_one (hk : K = 2 ∨ K = 3) :
    Realizes 1 K 27 49 (319/64) := by
  intro l
  constructor
  · apply located (d := desc) rfl hk (by norm_num : (0:ℝ) ≤ 319/64) 18
    all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
      b9,b8,b7,b6,b5,b3]
  apply by_steps (d := desc) rfl hk (by norm_num : (0:ℝ) < 319/64) 38
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem last_one (hk : K = 2 ∨ K = 3) :
    Realizes 1 K 27 50 (637/128) := by
  intro l
  constructor
  · apply located (d := desc) rfl hk (by norm_num : (0:ℝ) ≤ 637/128) 18
    all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
      b9,b8,b7,b6,b5,b3]
  apply by_steps (d := desc) rfl hk (by norm_num : (0:ℝ) < 637/128) 39
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem first_two (hk : K = 2 ∨ K = 3) :
    Realizes 2 K 157 307 (3201/64) := by
  intro l
  constructor
  · apply located (d := longer) rfl hk (by norm_num : (0:ℝ) ≤ 3201/64) 138
    all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
      b9,b8,b7,b6,b5,b3]
  apply by_steps (d := longer) rfl hk (by norm_num : (0:ℝ) < 3201/64) 276
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem fifty (hk : K = 2 ∨ K = 3) :
    Realizes 2 K 157 308 (50) := by
  intro l
  constructor
  · exact ScoreThree.at_fifty hk l
  apply by_steps (d := longer) rfl hk (by norm_num : (0:ℝ) < 50) 277
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem last_two (hk : K = 2 ∨ K = 3) :
    Realizes 2 K 157 309 (12797/256) := by
  intro l
  constructor
  · apply located (d := longer) rfl hk (by norm_num : (0:ℝ) ≤ 12797/256) 138
    all_goals norm_num [Track.offset,poly,ScoreThree.dirIV,difference,pairUp,tripUp,quartUp,
      b9,b8,b7,b6,b5,b3]
  apply by_steps (d := longer) rfl hk (by norm_num : (0:ℝ) < 12797/256) 278
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem near_one (hk : K = 2 ∨ K = 3) :
    Realizes 1 K 19766416387819171188 39532832775638342371 (4413436023838113249/10^18) := by
  intro l
  constructor
  · exact ScoreThree.just_above_one hk l
  apply by_steps (d := desc) rfl hk (by norm_num : (0:ℝ) < 4413436023838113249/10^18) 39532832775638342360
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem near_two (hk : K = 2 ∨ K = 3) :
    Realizes 2 K 9788372796582397401210 19576745593164794802414 (45695533723655195862/10^18) := by
  intro l
  constructor
  · exact ScoreThree.just_above_two hk l
  apply by_steps (d := longer) rfl hk (by norm_num : (0:ℝ) < 45695533723655195862/10^18) 19576745593164794802383
  all_goals norm_num [start,delta,entries,Triple.step,Triple.up,pairUp,tripUp,quartUp,
    b9,b8,b7,b6,b5,b3]

theorem low_one (hk : K = 2 ∨ K = 3) :
    IsLeast (scores 1 K 3 5) (-375039536/148997365) := by
  have he := ((five hk 48).2.mpr rfl)
  obtain ⟨c,hn,hc⟩ := he
  have ho : desc.Outside 5 := by
    refine ⟨by norm_num,?_⟩
    rw [param,first_one (by norm_num)]
    norm_num [small]
  obtain ⟨i,hh,hi⟩ := (wins_iff (d := desc) rfl ho hk).mp hc
  have hl := hh.length
  rw [hn,origin,offset] at hl
  have hm : i = 40 := by omega
  subst i
  have hv : desc.G 5 40 = -375039536/148997365 := by
    norm_num [G,entries,Triple.gap,Triple.up,pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b3]
  rw [← hv]
  exact hi.least rfl ho hk

theorem low_two (hk : K = 2 ∨ K = 3) :
    IsLeast (scores 2 K 3 50) (-7107005582482470464/841361655041362499) := by
  obtain ⟨c,hn,hc⟩ := (fifty hk 308).2.mpr rfl
  have ho : longer.Outside 50 := by
    refine ⟨by norm_num,?_⟩
    rw [param,ScoreThree.first_two (by norm_num)]
    norm_num [double]
  obtain ⟨i,hh,hi⟩ := (wins_iff (d := longer) rfl ho hk).mp hc
  have hl := hh.length
  rw [hn,origin,offset] at hl
  have hm : i = 290 := by omega
  subst i
  have hv : longer.G 50 290 = -7107005582482470464/841361655041362499 := by
    norm_num [G,entries,Triple.gap,Triple.up,pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b3]
  rw [← hv]
  exact hi.least rfl ho hk

end Examples
end Patterns.Weighted.ScoreThree.Track
