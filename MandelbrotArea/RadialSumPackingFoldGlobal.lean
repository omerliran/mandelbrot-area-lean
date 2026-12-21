module

public import MandelbrotArea.RadialSumPackingFoldFlow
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
/-!
# A convergent expansion with exact attachment derivatives and full charts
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

@[expose] public def inherited (s : ℝ) (e : Edge) :=
  potential s (child s e.2 (extended e.1))

public theorem inherited_sum (a : Scale s) (e : 1 < s) :
    HasSum (inherited s) ((∑' U, potential s (extended U))-volume.real attracting) := by
  have P (U : ↑components) : HasSum (fun v ↦ inherited s (U,v))
      (potential s (extended U)-volume.real U.val) := by
    rw [← cost_chart]
    exact balance a e (good_chart U)
  have G := (sum_parents a e).hasSum.sub component_total
  have S : Summable (inherited s) := by
    apply (summable_prod_of_nonneg (f:=inherited s) (fun _ ↦ positive _ _)).mpr
    exact ⟨fun U ↦ (P U).summable,G.summable.congr fun U ↦ (P U).tsum_eq.symm⟩
  apply S.hasSum_iff.mpr
  rw [S.tsum_prod]
  exact (G.congr_fun (fun U ↦ (P U).tsum_eq)).tsum_eq

@[expose] public def prediction (s : ℝ) : ↑components → ℝ :=
  Function.extend target (inherited s) (fun _ ↦ 0)

public lemma at_primitive (s : ℝ) (h : U ∉ range target) : prediction s U = 0 :=
  Function.extend_apply' _ _ _ h

public lemma at_child (s : ℝ) (e : Edge) :
    prediction s (target e) = inherited s e := Affine.distinct.extend_apply _ _ _

public theorem predictions (a : Scale s) (e : 1 < s) :
    HasSum (prediction s) ((∑' U, potential s (extended U))-volume.real attracting) :=
  (Affine.distinct.hasSum_iff (f:=prediction s) (fun _ h ↦ at_primitive s h)).mp
    ((inherited_sum a e).congr_fun (at_child s))

/-- The change in all energies when the model at an attachment is
replaced by the actual child. Primitive components have no incoming term. -/
@[expose] public def change (s : ℝ) (U : ↑components) :=
  potential s (extended U) - prediction s U

public theorem changes (a : Scale s) (e : 1 < s) :
    HasSum (change s) (volume.real attracting) := by
  have P := (sum_parents a e).hasSum.sub (predictions a e)
  rw [sub_sub_cancel] at P
  exact P

public theorem radial (a : Scale s) (e : 1 < s) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((∑' U, change s U : ℝ) : ℂ) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y,(changes a e).tsum_eq]

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
