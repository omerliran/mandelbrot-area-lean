module

public import MandelbrotArea.RadialSumWindowPoint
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
# Convergence in total variation from pointwise and mass convergence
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

/-- Scheffé's argument on an arbitrary index set. The approximants
need no summable pointwise majorant. -/
public theorem scheffe {κ : Type} {l : Filter κ} {A : κ → ι → ℝ} {B : ι → ℝ}
    (p : ∀ n i, 0 ≤ A n i) (q : ∀ i, 0 ≤ B i)
    (g : ∀ n, Summable (A n)) (h : Summable B)
    (point : ∀ i, Tendsto (fun n ↦ A n i) l (𝓝 (B i)))
    (mass : Tendsto (fun n ↦ ∑' i, A n i) l (𝓝 (∑' i, B i))) :
    Tendsto (fun n ↦ ∑' i, ‖A n i-B i‖) l (𝓝 0) := by
  let W := fun n i ↦ min (A n i) (B i)
  have u (n) (i) : 0 ≤ W n i := le_min (p _ _) (q _)
  have v (n) (i) : W n i ≤ B i := min_le_right ..
  have S (n) : Summable (W n) := Summable.of_nonneg_of_le (u n) (v n) h
  have L : Tendsto (fun n ↦ ∑' i, W n i) l (𝓝 (∑' i, B i)) := by
    apply tendsto_tsum_of_dominated_convergence h
    · intro i
      simpa only [min_self] using (point i).min (tendsto_const_nhds (x:=B i))
    · exact Eventually.of_forall fun n i ↦ (Real.norm_of_nonneg (u n i)).trans_le (v n i)
  have E (n) (i) : ‖A n i-B i‖ = A n i+B i-2*W n i := by
    rw [Real.norm_eq_abs]
    unfold W
    rcases le_total (A n i) (B i) with d|d
    · rw [abs_of_nonpos (sub_nonpos.mpr d),min_eq_left d]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr d),min_eq_right d]
    ring
  have T := (mass.add (tendsto_const_nhds (x:=∑' i, B i))).sub (L.const_mul 2)
  rw [show (∑' i, B i)+(∑' i, B i)-2*(∑' i, B i) = 0 by ring] at T
  refine T.congr fun n ↦ ?_
  simp_rw [E]
  rw [((g n).add h).tsum_sub ((S n).mul_left 2),(g n).tsum_add h,tsum_mul_left]
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
