module

public import MandelbrotArea.RadialSumWindowFields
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
# Convergence along all finite sets of modes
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

public lemma diagonal_filter :
    Tendsto (fun F : Finset ℕ ↦ F ×ˢ F) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro G
  filter_upwards [eventually_ge_atTop (G.image Prod.fst ∪ G.image Prod.snd)] with F h
  exact Finset.subset_product.trans (Finset.product_subset_product
    (Finset.union_subset_iff.mp h).1 (Finset.union_subset_iff.mp h).2)

public lemma take_square {Y : ℕ × ℕ → ℂ} {y : ℝ} {l : Finset ℕ → ℝ}
    (h : HasSum Y (y:ℂ)) (H : ∀ F : Finset ℕ, ∑ x ∈ F ×ˢ F, Y x = (l F:ℂ)) :
    Tendsto l atTop (𝓝 y) := by
  change Tendsto (fun F : Finset (ℕ × ℕ) ↦ ∑ x ∈ F, Y x) atTop (𝓝 (y:ℂ)) at h
  have p := (Complex.continuous_re.tendsto _).comp (h.comp diagonal_filter)
  simpa only [comp_def,H,Complex.ofReal_re] using p

public theorem actual_limit (a : Scale s) (U : ↑components) :
    Tendsto (fun F ↦ actualPart s F U) atTop (𝓝 (potential s (extended U))) :=
  take_square (actual a U) (fun F ↦ actual_eq a F U)

public theorem inherited_limit (a : Scale s) (e : Edge) :
    Tendsto (fun F ↦ inheritedPart s F e) atTop (𝓝 (inherited s e)) :=
  take_square (inherited_series a e) (fun F ↦ inherited_eq a F e)

public theorem assigned_limit (a : Scale s) (U : ↑components) :
    Tendsto (fun F ↦ assigned s F U) atTop (𝓝 (prediction s U)) := by
  unfold assigned prediction
  by_cases m : U ∈ range target
  · obtain ⟨e,rfl⟩ := m
    simp only [Affine.distinct.extend_apply]
    exact inherited_limit a e
  simp only [Function.extend_apply' _ _ _ m]
  exact tendsto_const_nhds

public lemma cost_limit (U : ↑components) :
    Tendsto (fun F ↦ cost (cut F U)) atTop (𝓝 (volume.real U.val)) := by
  simp only [cut,projected]
  exact mode_energy U
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
