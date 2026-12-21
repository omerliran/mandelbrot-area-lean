module

public import MandelbrotArea.RadialSumReciprocalSquare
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
# Infinite sums over every frequency and all large attachment orders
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

public abbrev Tail (q : ℕ) := {x : Turn × ℕ // q < orderOf x.1.val ∧ 0 < x.2}

public theorem tail_sum {D : Turn → ℕ → ℝ} (p : ∀ v j, 0 ≤ D v j)
    (h : ∀ F : Finset (Turn × ℕ), (∀ x ∈ F, q < orderOf x.1.val ∧ 0 < x.2) →
      (∑ x ∈ F, D x.1 x.2) ≤ B) :
    Summable (fun x : Tail q ↦ D x.val.1 x.val.2) ∧
      (∑' x : Tail q, D x.val.1 x.val.2) ≤ B := by
  have u (F : Finset (Tail q)) : (∑ x ∈ F, D x.val.1 x.val.2) ≤ B := by
    have a := h (F.image Subtype.val) (by
      intro x e
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp e
      exact y.property)
    rwa [Finset.sum_image (Subtype.val_injective.injOn)] at a
  have s : Summable (fun x : Tail q ↦ D x.val.1 x.val.2) :=
    summable_of_sum_le (fun _ ↦ p _ _) u
  exact ⟨s,s.tsum_le_of_sum_le u⟩

/-- For Q=a³ the full correction with inverse frequency weights
has tail bounded by a fixed constant times 1/a⁴. -/
public theorem weighted_rate (g : BoundedCollar U δ M) (l : 0 < n)
    (d : 16 ≤ δ*(n:ℝ)^2) :
    Summable (fun x : Tail (n^3) ↦ |correction U x.val.1 x.val.2| / x.val.2) ∧
    (∑' x : Tail (n^3), |correction U x.val.1 x.val.2| / x.val.2) ≤
      (736*π*M^2+budget U M)/(n:ℝ)^4 := by
  refine tail_sum (D:=fun v j ↦ |correction U v j|/j) (fun _ _ ↦ by positivity) ?_
  intro F h
  have a : 16*(n:ℝ)^4 ≤ δ*((n^3:ℕ):ℝ)^2 := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ (n:ℝ)^4 by positivity)]
  refine (weighted g (by positivity) (by positivity) a F h).trans_eq ?_
  push_cast
  field_simp

/-- For Q=a² the positive modes have total squared error O(1/a³). -/
public theorem square_rate (g : BoundedCollar U δ M) (l : 0 < n)
    (d : 16 ≤ δ*(n:ℝ)) :
    Summable (fun x : Tail (n^2) ↦ error U x.val.1 x.val.2) ∧
    (∑' x : Tail (n^2), error U x.val.1 x.val.2) ≤
      (4704*π*M^2+2*budget U M)/(n:ℝ)^3 := by
  refine tail_sum (D:=error U) (fun _ _ ↦ by unfold error; positivity) ?_
  intro F h
  have a : 16*(n:ℝ)^3 ≤ δ*((n^2:ℕ):ℝ)^2 := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right d (show 0 ≤ (n:ℝ)^3 by positivity)]
  refine (square_tail g (by positivity) (by positivity) a F h).trans_eq ?_
  push_cast
  field_simp

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
