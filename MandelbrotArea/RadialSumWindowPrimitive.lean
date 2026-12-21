module

public import MandelbrotArea.RadialSumPackedSigned
public import MandelbrotArea.RadialSumPackedStart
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
# A finite projection of any derivative, summed through every depth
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

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}

/-- Retain any finite set of modes in the derivative, then take
the primitive with zero constant term. -/
@[expose] public def primitive (F : Finset ℕ) (u : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ F, u i/((i+1:ℕ):ℂ) * z^(i+1)

public lemma slope (F : Finset ℕ) (u : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (primitive F u) (∑ i ∈ F, u i*z^i) z := by
  unfold primitive
  apply HasDerivAt.fun_sum
  intro i _
  have b : ((i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  refine ((hasDerivAt_pow (i+1) z).const_mul (u i/((i+1:ℕ):ℂ))).congr_deriv ?_
  rw [Nat.add_sub_cancel,← mul_assoc,div_mul_cancel₀ _ b]

public lemma admissible (F : Finset ℕ) (u : ℕ → ℂ) : Good (primitive F u) := by
  have h : Differentiable ℂ (primitive F u) := fun z ↦ (slope _ _ z).differentiableAt
  have d : Continuous (deriv (primitive F u)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (h.analyticAt z).deriv.continuousAt
  refine ⟨fun z _ ↦ h.analyticAt z,?_⟩
  exact (lintegral_ofReal_ne_top_iff_integrable (d.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (((d.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall)

public lemma squared (F : Finset ℕ) (u : ℕ → ℂ) (z : ℂ) :
    density (primitive F u) z =
      ∑ x ∈ F ×ˢ F, (u x.1*conj (u x.2))*basis x.1 x.2 z := by
  rw [density,(slope _ _ z).deriv,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,Finset.sum_mul_sum,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,map_pow,basis]
  ring

public theorem packed (a : Scale s) (F : Finset ℕ) (u : ℕ → ℂ) :
    kernel s F u = (potential s (primitive F u):ℂ) := by
  rw [← recover a (admissible F u).analytic,← kernel_formula a]
  apply congrArg (evaluate s)
  funext z
  rw [density,(slope _ _ z).deriv]
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
