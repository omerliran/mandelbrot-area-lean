module

public import MandelbrotArea.RadialSumContactPole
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
# Removing the discount in finite coefficient sums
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

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

public lemma step (v : AnalyticAt ℂ g 0) (u : ℝ) (j : ℕ) :
    coeff (primitive g u) (j+1) = coeff g (j+1) + (u:ℂ)*coeff (primitive g u) j := by
  have a : AnalyticAt ℂ (pole u) 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have p : pole u 0 ≠ 0 := by simp [pole]
  have d : AnalyticAt ℂ (primitive g u) 0 := v.div a p
  have q : AnalyticAt ℂ (fun z ↦ z^1*primitive g u z) 0 := (analyticAt_id.pow 1).mul d
  have e : primitive g u =ᶠ[𝓝 0] fun z ↦ g z+(u:ℂ)*(z^1*primitive g u z) := by
    filter_upwards [a.continuousAt.eventually_ne p] with z nz
    change g z/pole u z = g z+(u:ℂ)*(z^1*(g z/pole u z))
    field_simp
    unfold pole
    ring
  have m : coeff (primitive g u) (j+1) =
      coeff (fun z ↦ g z+(u:ℂ)*(z^1*primitive g u z)) (j+1) := by
    unfold coeff
    rw [e.iteratedDeriv_eq]
  have r : AnalyticAt ℂ (fun z ↦ (u:ℂ)*(z^1*primitive g u z)) 0 := analyticAt_const.mul q
  rw [m,coeff_add v r,coefficient_scale q,coeff_shift d 1]
  simp

public lemma first (g : ℂ → ℂ) (u : ℝ) :
    coeff (primitive g u) 0 = coeff g 0 := by simp [primitive,coeff,pole]

public lemma continuous_discount (v : AnalyticAt ℂ g 0) (j : ℕ) :
    Continuous (fun u : ℝ ↦ coeff (primitive g u) j) := by
  induction j with
  | zero => simp only [first]; exact continuous_const
  | succ j ih =>
    simp only [step v]
    exact continuous_const.add (Complex.continuous_ofReal.mul ih)

@[expose] public def cumulative (g : ℂ → ℂ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), coeff g i

public lemma undiscount (v : AnalyticAt ℂ g 0) (j : ℕ) :
    coeff (primitive g 1) j = cumulative g j := by
  induction j with
  | zero => simp [first,cumulative]
  | succ j ih =>
    rw [step v,Complex.ofReal_one,one_mul,ih,cumulative,cumulative,Finset.sum_range_succ
      (f:=coeff g) (n:=j+1),add_comm]

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
