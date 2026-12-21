module

public import MandelbrotArea.RadialSumSatelliteAbsolute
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

/-!
# From all Taylor modes to the total area discrepancy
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

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

public lemma model_j (U : ↑components) (v : Turn) (j : ℕ) :
    projected U v j = π*mode (model U v) j := by
  rw [projected,mode,model_coeff,mul_assoc]

public theorem projected_bound (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ projected U e.1.val e.2) ∧
    (∑' e : Above Q × ℕ, projected U e.1.val e.2) ≤ 2*π*M^2*span U Q := by
  obtain ⟨b,k⟩ := model_series g
  simp only [model_j,tsum_mul_left]
  exact ⟨b.mul_left _,(mul_le_mul_of_nonneg_left k Real.pi_pos.le).trans_eq (by ring)⟩

public lemma subtract {f g h : ι → ℝ} (u : ∀ i, f i-g i = h i)
    (a : Summable g) (b : Summable fun i ↦ |h i|) :
    Summable f ∧ |(∑' i, f i) - ∑' i, g i| ≤ ∑' i, |h i| := by
  have s : Summable h := Summable.of_norm (by simpa only [Real.norm_eq_abs] using b)
  have t : Summable f := (s.add a).congr fun i ↦ (sub_eq_iff_eq_add.mp (u i)).symm
  refine ⟨t,?_⟩
  rw [← t.tsum_sub a]
  simp only [u]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm s.norm

public theorem child_bound (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ modeArea U e.1.val e.2) ∧
      |(∑' e : Above Q × ℕ, modeArea U e.1.val e.2) -
        ∑' e : Above Q × ℕ, projected U e.1.val e.2| ≤ 66*π*M^2*span U Q^2 := by
  obtain ⟨a,b⟩ := absolute g
  obtain ⟨u,v⟩ := subtract (f:=fun e : Above Q × ℕ ↦ modeArea U e.1.val e.2)
    (fun _ ↦ rfl) (projected_bound g).1 a
  exact ⟨u,v.trans b⟩

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
