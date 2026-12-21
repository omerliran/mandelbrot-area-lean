module

public import MandelbrotArea.RadialSumReciprocalParseval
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
import all Ray.Koebe.DiskArea

/-!
# Exact area with multiplicity as a sum of all Taylor modes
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

/-- Exact energy identity, also for maps with overlap and for infinite energy. -/
public theorem energy_series (a : AnalyticOnNhd ℂ f (ball 0 1)) :
    energy f = ∑' j : ℕ, ENNReal.ofReal (π * j * ‖coeff f j‖ ^ 2) := by
  let ρ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k:ℝ) + 1)
  have h (k : ℕ) : 0 ≤ ρ k ∧ ρ k < 1 := by
    unfold ρ
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by simp) (by positivity)),
      sub_lt_self _ (by positivity)⟩
  have m : Monotone ρ := by
    intro j k jk
    unfold ρ
    gcongr
  have t : Tendsto ρ atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)
  have E : ball (0:ℂ) 1 = ⋃ k, ball 0 (ρ k) := by
    ext z
    simp only [mem_iUnion, mem_ball_zero_iff]
    exact ⟨fun e ↦ (t.eventually (lt_mem_nhds e)).exists,
      fun ⟨k,e⟩ ↦ e.trans (h k).2⟩
  have c : Monotone (fun k ↦ ball (0:ℂ) (ρ k)) := fun _ _ l ↦ ball_subset_ball (m l)
  rw [energy, E, setLIntegral_iUnion_of_directed _ c.directed_le]
  simp only [inner_series a (h _).1 (h _).2]
  have u (n : ℕ) : Monotone (fun k ↦
      ENNReal.ofReal (π * n * ‖coeff f n‖ ^ 2 * ρ k ^ (2*n))) := by
    intro j k l
    have := (h j).1
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact m l
  rw [DiskArea.iSup_tsum u]
  apply tsum_congr
  intro n
  apply iSup_eq_of_tendsto (u n)
  simpa only [one_pow,mul_one] using
    ENNReal.tendsto_ofReal ((t.pow (2*n)).const_mul (π * n * ‖coeff f n‖ ^ 2))

public theorem finite_energy (a : AnalyticOnNhd ℂ f (ball 0 1)) (F : Finset ℕ) :
    ENNReal.ofReal (π * ∑ j ∈ F, (j:ℝ) * ‖coeff f j‖ ^ 2) ≤ energy f := by
  rw [energy_series a, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  simp only [← mul_assoc]
  exact ENNReal.sum_le_tsum _

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
