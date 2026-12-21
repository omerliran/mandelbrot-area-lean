module

public import MandelbrotArea.RadialSumReciprocalSeries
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
# An unrestricted sum over labels and coefficients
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

@[expose] public def mode (f : ℂ → ℂ) (j : ℕ) : ℝ := j * ‖coeff f j‖^2

public lemma mode_nonneg (f : ℂ → ℂ) (j : ℕ) : 0 ≤ mode f j := by
  unfold mode
  positivity

public theorem Valence.modes (v : Valence I Y d)
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1))
    (b : ∀ i, MapsTo (Y i) (ball 0 1) (ball 0 1)) (F : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ F, mode (Y i) j) ≤ (d:ℝ) := by
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg (fun _ _ ↦ mode_nonneg _ _)))]
  refine (Finset.sum_le_sum (fun i _ ↦ finite_energy (a i) F)).trans ?_
  refine (v.energy_le a b).trans ?_
  rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, mul_comm π,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ENNReal.coe_nnreal_eq, NNReal.coe_real_pi]

public theorem family_sum (v : ∀ I : Finset ι, Valence I Y d)
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1))
    (b : ∀ i, MapsTo (Y i) (ball 0 1) (ball 0 1)) :
    Summable (fun e : ι × ℕ ↦ mode (Y e.1) e.2) ∧
      (∑' e : ι × ℕ, mode (Y e.1) e.2) ≤ (d:ℝ) := by
  have B (s : Finset (ι × ℕ)) : (∑ e ∈ s, mode (Y e.1) e.2) ≤ (d:ℝ) := by
    have l : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun e h ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg l (fun _ _ _ ↦ mode_nonneg _ _)).trans ?_
    rw [Finset.sum_product]
    exact (v _).modes a b _
  have h : Summable (fun e : ι × ℕ ↦ mode (Y e.1) e.2) :=
    summable_of_sum_le (fun _ ↦ mode_nonneg _ _) B
  exact ⟨h,h.tsum_le_of_sum_le B⟩

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
