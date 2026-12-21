module

public import MandelbrotArea.RadialSumAnnulusQuotient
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Calculating each input from an actual center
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

public theorem solve_eq (i : Other) (k : ℕ) :
    solve (coeff (extended i.val)) k = coeff (field i k) := by
  have m := mem_ball_self (x:=(0:ℂ)) one_pos
  have g := dirichlet i.val 0 m
  have a : AnalyticAt ℂ (fun z ↦ scale (extended i.val z)) 0 :=
    analyticAt_const.mul (g.add analyticAt_const)
  have u (z) (h : z ∈ ball (0:ℂ) 1) : scale (extended i.val z) ≠ 0 :=
    norm_pos_iff.mp (one_pos.trans_le (annular (parts i (inside _ h))).1)
  induction k with
  | zero =>
    funext j
    rw [show field i 0 = deriv (extended i.val) by funext z; simp [field],Reversion.diff]
    rfl
  | succ k ih =>
    rw [solve,ih,denominator_eq g]
    refine quotient_eq a (field_analytic i (k+1) _ m) (u _ m) ?_
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z h
    simp only [field,pow_succ,mul_assoc,inv_mul_cancel₀ (u z h),mul_one]

/-- The coefficient inputs use only the center and its period. -/
public theorem from_center (i : Other) (k j : ℕ) :
    row k (i,j) =
      π*‖solve (Jet.value (central i.val).val (period i.val-1)) k j‖^2/(j+1) := by
  have h : Jet.value (central i.val).val (period i.val-1) = coeff (extended i.val) := by
    have u : index (central i.val) = period i.val-1 := by rw [index,central_spec]
    funext n
    rw [← u,Jet.value_eq,LogDisk.coefficient_eq]
  rw [h,solve_eq]
  rfl

open Lauricella (K)

public lemma coefficients_alg (U : ↑components) (j : ℕ) : coeff (extended U) j ∈ K := by
  let u : TracePair.Node (period U) := ⟨U,Collar.mem_block.mpr rfl⟩
  rw [LogDisk.coefficient_eq]
  change column j u ∈ K
  rw [← TracePair.value_eq]
  exact (TracePair.value j u).property

public lemma quotient_alg {D F : ℕ → ℂ} (a : ∀ j, D j ∈ K) (b : ∀ j, F j ∈ K)
    (n : ℕ) : quotient D F n ∈ K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [quotient]
    refine K.div_mem (K.sub_mem (b _) (K.sum_mem ?_)) (a _)
    intro i m
    rw [ite_eq_left (Finset.mem_range.mp m)]
    exact K.mul_mem (ih _ (Finset.mem_range.mp m)) (a _)

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
