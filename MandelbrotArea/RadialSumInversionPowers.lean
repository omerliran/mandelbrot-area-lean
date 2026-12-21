module

public import MandelbrotArea.RadialSumInversionRational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The exterior contribution from finite rational inputs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

/-- A triangular rational array. Only the known Laurent coefficients
up to order j are used to compute column j. -/
@[expose] public def powers : ℕ → ℕ → ℚ
  | 0 => fun j ↦ if j = 0 then 1 else 0
  | k+1 => divide (fun j ↦ if 1 ≤ j then powers k (j-1) else 0)

public lemma base_ne : ∀ᶠ z in 𝓝 (0:ℂ), base z ≠ 0 :=
  base_analytic.continuousAt.eventually_ne (by simp [base])

public theorem powers_eq (k j : ℕ) :
    (powers k j:ℂ) = coeff (fun z ↦ outer z^k) j := by
  have a := outer_analytic 0 (mem_ball_self one_pos)
  induction k generalizing j with
  | zero =>
    simp only [powers,pow_zero,Jet.coeff_of_one]
    split <;> simp
  | succ k ih =>
    rw [powers]
    apply recover (f:=fun z ↦ z^1*(outer z)^k) _ (a.pow _) _
    · intro i
      rw [coeff_shift (f:=fun z ↦ outer z^k) (a.pow k)]
      split
      · exact ih _
      simp
    filter_upwards [base_ne] with z h
    change outer z^(k+1)*base z = z^1 * outer z^k
    rw [pow_succ,mul_assoc,show outer z*base z=z from div_mul_cancel₀ _ h,pow_one,mul_comm]

public theorem entry_coeff (k j : ℕ) :
    coeff (pull outer (testPower k)) j =
      ((j:ℂ)+1)*(powers (k+1) (j+1):ℂ)/((k:ℂ)+1) := by
  have y : deriv (fun z ↦ outer z^(k+1)) =ᶠ[𝓝 (0:ℂ)]
      fun z ↦ ((k:ℂ)+1)*pull outer (testPower k) z := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z h
    rw [deriv_fun_pow (outer_analytic z h).differentiableAt,Nat.add_sub_cancel,
      pull,testPower,Nat.cast_add,Nat.cast_one]
    ring
  have a := test_analytic (power_analytic k) outer_analytic outer_maps 0 (mem_ball_self one_pos)
  have e := coeff_congr y j
  rw [Reversion.diff,coefficient_scale a] at e
  rw [powers_eq,eq_div_iff (show (k:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k),e,mul_comm]
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
