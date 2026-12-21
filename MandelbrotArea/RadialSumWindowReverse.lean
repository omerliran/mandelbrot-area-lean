module

public import MandelbrotArea.RadialSumWindowCancel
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
# The unrestricted outer sum after cancellation of the off-diagonal entries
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
variable {ξ : ↑components → ℂ}

public theorem diagonal_area :
    HasSum (fun i : ℕ ↦ ∑' U, π * ‖modes U i‖^2/(i+1:ℝ)) (volume.real attracting) := by
  let W := fun (U : ↑components) (i : ℕ) ↦ π * ‖modes U i‖^2/(i+1:ℝ)
  have A (U : ↑components) : HasSum (W U) (volume.real U.val) := mode_energy U
  have S : Summable (uncurry W) := by
    apply (summable_prod_of_nonneg (f:=uncurry W) (fun _ ↦ by unfold uncurry W;positivity)).mpr
    exact ⟨fun U ↦ (A U).summable,component_total.summable.congr fun U ↦ (A U).tsum_eq.symm⟩
  apply S.prod_symm.prod.hasSum_iff.mpr
  change (∑' i, ∑' U, W U i) = _
  rw [S.tsum_comm]
  simp_rw [(A _).tsum_eq,component_total.tsum_eq]

/-- Without component weights, arbitrary finite sets of pairs
work after summing over components. There is no requirement that
such sets be Cartesian squares. -/
public theorem reverse_all (a : Scale s) :
    HasSum (fun x ↦ ∑' U, delta s U x) (volume.real attracting:ℂ) := by
  have D : Injective (fun i : ℕ ↦ (i,i)) := fun _ _ h ↦ congrArg Prod.fst h
  apply (D.hasSum_iff (f:=fun x ↦ ∑' U, delta s U x) ?_).mp
  · exact (Complex.hasSum_ofReal.mpr diagonal_area).congr_fun fun i ↦
      (diagonal_cell a i).tsum_eq
  · rintro ⟨i,j⟩ h
    exact (vanish a (show i ≠ j from fun t ↦ h ⟨i,by simp [t]⟩)).tsum_eq

/-- This equality concerns the two iterated series. It does not
assume absolute summability on the full product. -/
public theorem interchange_all (a : Scale s) (e : 1 < s) :
    (∑' x, ∑' U, delta s U x) = ∑' U, ∑' x, delta s U x := by
  simp_rw [(delta_sum a _).tsum_eq]
  rw [(reverse_all a).tsum_eq,← Complex.ofReal_tsum,(changes a e).tsum_eq]
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
