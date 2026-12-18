module

public import MandelbrotArea.AnalyticValues
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reduction of the exceptional set problem to one integral
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory Periods LatticeTheta
open LatticeTheta.Quartic (Result direct directF)

@[expose] public def combinedDensity := quadrature (size_pos _) Quartic.A

public theorem combined_value : IntegralValue combinedDensity (16-4*volume.real exceptional) := by
  have p : HasSum (LatticeTheta.term Quartic.A (1/4))
      ((16-4*volume.real exceptional:ℝ):ℂ) := by
    push_cast
    exact Quartic.zero_channel
  exact lattice (size_pos _) Quartic.A Quartic.degree_A.2 p

public theorem exceptional_area : volume.real exceptional =
    (16-(∫ t in Ioo (0:ℝ) 1, combinedDensity t))/4 := by
  rw [combined_value.value]
  ring

public theorem grid_limit :
    Tendsto gridGap atTop (𝓝 ((16-(∫ t in Ioo (0:ℝ) 1, combinedDensity t))/4)) := by
  have h := Quartic.grid
  rw [theta,Quartic.zero_channel.tsum_eq] at h
  rw [combined_value.value]
  simpa using h

public theorem null_iff : volume exceptional = 0 ↔
    (∫ t in Ioo (0:ℝ) 1, combinedDensity t) = 16 := by
  rw [Quartic.null_iff,theta,Quartic.zero_channel.tsum_eq,combined_value.value]
  exact_mod_cast (Iff.rfl : (16-4*volume.real exceptional:ℝ) = 16 ↔ _)

end
end MandelbrotArea.AnalyticSum
