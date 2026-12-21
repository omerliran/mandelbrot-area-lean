module

public import MandelbrotArea.RadialSumInversionConcentrationRows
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The same trace controls the limiting exceptional integral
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



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

@[expose] public def residue (P : Polynomial ℂ) := (portion (value P) exceptional).toReal/π

public lemma local_bound (d : P₁.natDegree ≤ n) (z : ℂ) :
    ‖value P₁ z‖^2 ≤ total P₁ * trace n (fun k ↦ ‖value (basis k) z‖^2) := by
  have c := cauchy d (fun k ↦ z^k)
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le d) z] at c
  simp only [basis,value,Polynomial.eval_X_pow]
  exact c

public theorem residual_bound (d : P₁.natDegree ≤ n) :
    residue P₁ ≤ total P₁ * trace n (fun k ↦ residue (basis k)) := by
  let S := flip '' exceptional
  let f (k : ℕ) (z : ℂ) := (k+1:ℝ)*‖value (basis k) z‖^2
  have H (k : ℕ) (_ : k ∈ Finset.range (n+1)) : IntegrableOn (f k) S :=
    (energy (basis k) (within residual)).integrable.const_mul _
  have u : (∫ z in S, ‖value P₁ z‖^2) ≤
      ∫ z in S, total P₁ * ∑ k ∈ Finset.range (n+1), f k z :=
    setIntegral_mono_on (energy P₁ (within residual))
      ((integrable_finsetSum _ H).const_mul _) (measurable residual)
      (fun z _ ↦ local_bound d z)
  rw [integral_const_mul,integral_finsetSum _ H] at u
  simp only [f,integral_const_mul] at u
  simp only [residue,image_mass residual,trace,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right u Real.pi_pos.le

public theorem limiting (P : Polynomial ℂ) :
    Tendsto (gap P) atTop (𝓝 (residue P)) := by
  have y := (series (regular P)).mul_left π⁻¹
  rw [norm_eq,mul_sub,inv_mul_cancel_left₀ Real.pi_ne_zero,← div_eq_inv_mul] at y
  have b : HasSum (contribution P) (total P - residue P) :=
    y.congr_fun fun i ↦ by rw [entry_eq,inv_mul_cancel_left₀ Real.pi_ne_zero]
  have t : Tendsto (fun J ↦ ∑ i ∈ J, contribution P i) atTop (𝓝 (total P - residue P)) := b
  unfold gap
  simpa only [sub_sub_cancel] using tendsto_const_nhds (x:=total P) |>.sub t
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
