module

public import MandelbrotArea.RadialSumPackingFoldMass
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
# A strict contraction on the full Dirichlet energy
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

@[expose] public def cost (f : ℂ → ℂ) := (energy f).toReal
@[expose] public def factor (s : ℝ) := (s^2)⁻¹

public structure Good (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball 0 1)
  finite : energy f ≠ ⊤

public lemma cost_nn (f : ℂ → ℂ) : 0 ≤ cost f := ENNReal.toReal_nonneg

public lemma factor_nn (s : ℝ) : 0 ≤ factor s := by unfold factor; positivity

public lemma factor_lt (e : 1 < s) : factor s < 1 := by
  apply inv_lt_one_of_one_lt₀
  nlinarith

public lemma one_level (a : Scale s) (g : Good f) :
    (∑' v, energy (child s v f)) ≠ ⊤ := by
  have H := ne_top_of_le_ne_top g.finite (inequality a g.analytic)
  have E := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos a.pos)).ne'
  exact fun k ↦ H (ENNReal.mul_eq_top.mpr (.inl ⟨E,k⟩))

public lemma good_child (a : Scale s) (v : Turn) (g : Good f) :
    Good (child s v f) :=
  ⟨child_analytic a v g.analytic, ENNReal.ne_top_of_tsum_ne_top (one_level a g) v⟩

public theorem contraction (a : Scale s) (g : Good f) :
    Summable (fun v ↦ cost (child s v f)) ∧
    (∑' v, cost (child s v f)) ≤ factor s*cost f := by
  refine ⟨ENNReal.summable_toReal (one_level a g),?_⟩
  have H := ENNReal.toReal_mono g.finite (inequality a g.analytic)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (one_level a g))] at H
  rw [factor,le_inv_mul_iff₀ (sq_pos_of_pos a.pos)]
  exact H

public theorem energy_chart (U : ↑components) : energy (extended U) = volume U.val := by
  have d (z : ℂ) (m : z ∈ ball (0:ℂ) 1) :
      HasFDerivWithinAt (extended U) (fderiv ℝ (extended U) z) (ball 0 1) z :=
    ((Moments.dirichlet U z m).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← Moments.image U,← lintegral_abs_det_fderiv_eq_addHaar_image volume
    measurableSet_ball d (Moments.one_to_one U)]
  apply setLIntegral_congr_fun measurableSet_ball
  intro z m
  simp only [Complex.fderiv_det (Moments.dirichlet U z m).differentiableAt,abs_sq]

public lemma good_chart (U : ↑components) : Good (extended U) := by
  refine ⟨Moments.dirichlet U,?_⟩
  rw [energy_chart]
  have P : U.val ⊆ attracting := by
    rw [← components_cover]
    exact subset_iUnion (fun V : ↑components ↦ V.val) U
  exact measure_ne_top_of_subset (P.trans all_subset) Interior.finite_M

public theorem cost_chart (U : ↑components) : cost (extended U) = volume.real U.val := by
  rw [cost,energy_chart,measureReal_def]

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
