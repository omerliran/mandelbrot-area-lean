module

public import MandelbrotArea.PushRingSignal
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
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
# Interpolating at an expanding prefix suffices for finding a center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

@[expose] public def Cost (B A ρ : ℝ) (k m : ℕ) :=
  2^74*(k:ℝ)^8*(m:ℝ)^4*A^2*ρ ≤ B^5

variable {ρ : ℝ}

public lemma Cost.root (g : Cost B A ρ k m) (p : 0 < B) (v : 0 ≤ ρ) :
    2^37*(k:ℝ)^4*(m:ℝ)^2*A*Real.sqrt (ρ/B) ≤ B^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ p]
  unfold Cost at g
  linarith only [g]

public lemma Cost.small (g : Cost B A ρ k m) (p : 0 < B) (v : 0 ≤ ρ)
    (y : 0 < k) (q : 0 < m) (w : 1 ≤ A) (u : B ≤ 2) :
    2^35*(k:ℝ)^4*(m:ℝ)^2*ρ ≤ B^2 ∧ 2*ρ ≤ B := by
  have e : 1 ≤ (k:ℝ)^4*(m:ℝ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast y)) (one_le_pow₀ (by exact_mod_cast q))
  have b := one_le_mul_of_one_le_of_one_le e (one_le_pow₀ (n:=2) w)
  have t : 2^35*(k:ℝ)^4*(m:ℝ)^2*ρ ≤ B^2 := by
    unfold Cost at g
    linarith only [g,mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (k:ℝ)^4*(m:ℝ)^2*ρ),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le u 3) (sq_nonneg B),
      show 0 ≤ (k:ℝ)^4*(m:ℝ)^2*ρ by positivity]
  exact ⟨t,by linarith only [t,v,mul_le_mul_of_nonneg_right e v,
    mul_le_mul_of_nonneg_right u p.le]⟩

public theorem locate (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (a : weights c n ≤ A) (g : Cost B A ‖critical n c‖ k m) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have h := (g.small p (norm_nonneg _) y q ((weights_one _ _).trans a)
    ((u 0 l).trans (critical_bound s.exceptional_mem.1 0))).2
  have t : 128 * weights c n * Real.sqrt (‖critical n c‖/B) ≤ error c n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^4*(m:ℝ)^2)
    linarith only [signal s l q u p y d b,g.root p (norm_nonneg _),
      mul_le_mul_of_nonneg_right a
        (show 0 ≤ (k:ℝ)^4*(m:ℝ)^2*Real.sqrt (‖critical n c‖/B) by positivity)]
  have f := deep_of_gain s p (absorb_terminal s l u p h t)
  obtain ⟨_,_,_,_,r,j⟩ := gap_charts (half_pos p) (gap_clear u h)
  obtain ⟨G,m,_,e⟩ := r.deep_center (j.symm ▸ f) (s.no_center n)
  exact ⟨G,m,e⟩

public theorem find (s : InfiniteReturns c) (l : 0 < n)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (a : weights c n ≤ A) (g : Cost B A ‖critical n c‖ k n) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have t := (g.small p (norm_nonneg _) y l ((weights_one _ _).trans a)
    ((u 0 l).trans (critical_bound s.exceptional_mem.1 0))).1
  exact locate s l l u p y (strength s l u p y t).2 b a g

end Rings

end
end MandelbrotArea.Periods.Pushforward
