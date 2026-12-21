module

public import MandelbrotArea.SurgeryYoungTrigger
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stopping at a closer component of unknown period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

@[expose] public def residue (c : ℂ) (n : ℕ) := (n+1)%period (closest c n)

public lemma residue_le (c : ℂ) (n : ℕ) : residue c n ≤ n := by
  have y := (Nat.mod_lt (n+1) (period_pos (closest c n))).trans_le (closest_spec c n).1
  exact Nat.le_of_lt_succ y

public theorem Tube.nearest (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (p : 0 < L) (b : 1 ≤ B) (u : R*‖dyn c n‖ ≤ ‖critical n c‖)
    (h : L*‖deriv (critical n) c‖ ≤ 4*‖critical n c‖)
    (v : 2*proximity c n ≤ L)
    (e : ‖dyn c (n+1)‖ ≤ B*‖dyn c (residue c n)‖) :
    ∃ V, Shadow.Window c V (n+1) L (12*B/ρ) := by
  refine ⟨closest c n,p,(closest_spec c n).1,?_,?_⟩
  · change proximity c n ≤ _
    linarith only [v]
  intro a m
  apply (T.capped s (mem_sphere.mp m).le u h (residue_le c n) e).trans
  have w : 1 ≤ 12*B/ρ := (le_div_iff₀ T.thickness).mpr (by linarith only [b,T.thin])
  have A := pow_le_pow_right₀ w (show 1 ≤ (n+1)/period (closest c n) from
    Nat.div_pos (closest_spec c n).1 (period_pos _))
  rwa [pow_one] at A
end Young

end
end MandelbrotArea.Periods.Surgery
