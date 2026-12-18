module

public import MandelbrotArea.PushInverseDetect
public import MandelbrotArea.PushExitCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A large-scale escape criterion without signed or unsigned derivative sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm
namespace Nearby

open Renorm.Recurrence Renorm.Visits

public theorem detects (s : InfiniteReturns c) (l : 0 < n)
    (b : 0 < B) (a : clearance c n B) (p : 0 < r) (e : 4*r < dist c y)
    (d : 1 ≤ L) (v : (1+L)*dist c y ≤ B^2) (u : 2*((n:ℝ)+1)^4 ≤ L^(k+1))
    (h : ball y (4*r) ⊆ gone c m) :
    (3*r)^k*r^2 ≤ 3*m*dist c y^(k+1)*(‖signed n (invDyn c)‖+‖invDyn c n‖) := by
  have q : 2*total n (invDyn c) ≤ L^(k+1) := by
    rw [total_eq]
    exact (mul_le_mul_of_nonneg_left (no_short s n).mass (by norm_num : (0:ℝ) ≤ 2)).trans u
  apply crowded (chain s.nonzero n) (critical_bound s.exceptional_mem.1 0) rfl l p e d _ q h
  rintro (_|i) t j
  · omega
  linarith only [v,away a b j,dist_triangle (critical (i+1) c) y c,dist_comm y c]

public structure Opening (c : ℂ) (n m k : ℕ) (y : ℂ) (r B L : ℝ) : Prop where
  length : 0 < n
  time : 0 < m
  pos : 0 < B
  gap : clearance c n B
  close : 2*‖critical n c‖ ≤ B
  radius : 0 < r
  inside : 4*r < dist c y
  exits : ball y (4*r) ⊆ gone c m
  scale : 1 ≤ L
  distance : (1+L)*dist c y ≤ B^2
  degree : 2*((n:ℝ)+1)^4 ≤ L^(k+1)
  size : 384*m*dist c y^(k+1)*((n:ℝ)+1)^4*Real.sqrt (‖critical n c‖/B) ≤ (3*r)^k*r^2

public theorem Opening.find (t : Opening c n m k y r B L) (s : InfiniteReturns c) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have j := t.size.trans (detects s t.length t.pos t.gap t.radius t.inside t.scale
    t.distance t.degree t.exits)
  have w := t.time
  have o : 0 < dist c y := (mul_pos (by norm_num : (0:ℝ) < 4) t.radius).trans t.inside
  have a := t.pos
  have h : Renorm.Deep c n (B/2) := by
    apply deep_of_gain s a
    apply absorb_terminal s t.length t.gap a t.close
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*m*dist c y^(k+1))
    linarith only [j,mul_le_mul_of_nonneg_left (no_short s n).mass
      (show 0 ≤ (m:ℝ)*dist c y^(k+1)*Real.sqrt (‖critical n c‖/B) by positivity)]
  obtain ⟨_,_,_,_,d,e⟩ := gap_charts (half_pos a) (gap_clear t.gap t.close)
  obtain ⟨G,b,_,q⟩ := d.deep_center (e.symm ▸ h) (s.no_center n)
  exact ⟨G,b,q⟩

@[expose] public def opens (c : ℂ) (n : ℕ) := ∃ m k y r B L, Opening c n m k y r B L

public theorem covered (s : InfiniteReturns c) (p : 0 < A)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ opens c n) : Ample c := by
  apply score_sequence p
  apply h.mono
  rintro n ⟨d,_,_,_,_,_,_,v⟩
  exact ⟨d,v.find s⟩

end Nearby

end
end MandelbrotArea.Periods.Pushforward
