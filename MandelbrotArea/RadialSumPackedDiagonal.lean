module

public import MandelbrotArea.RadialSumPackedBasis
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
# Mixed monomial entries and their exact source terms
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

public lemma diagonal (i : ℕ) :
    (∫ z in ball (0:ℂ) 1, basis i i z) = ((π/(i+1:ℝ):ℝ):ℂ) := by
  have A (z : ℂ) : basis i i z = (‖z^i‖^2:ℝ) := by
    rw [basis,← map_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h : AnalyticOnNhd ℂ (fun z : ℂ ↦ z^i) (ball 0 1) := by
    intro z _
    fun_prop
  have m : Continuous (fun z : ℂ ↦ ‖z^i‖^2) := by fun_prop
  have E (j : ℕ) : coeff (fun z : ℂ ↦ z^i) j = if j = i then (1:ℂ) else 0 := by
    rw [coeff,iteratedDeriv_fun_pow_zero]
    split
    · subst j
      exact div_self (by exact_mod_cast (Nat.factorial_pos i).ne')
    simp
  simp_rw [A]
  rw [integral_complex_ofReal,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)) m.aestronglyMeasurable,Moments.bergman h,
    tsum_eq_single i]
  · simp only [E,ite_true,norm_one,one_pow,mul_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
  intro j x
  simp [E,x]

@[expose] public def origin (i j : ℕ) : ℝ := if i = j then π/(i+1:ℝ) else 0

public lemma integral_basis (i j : ℕ) :
    (∫ z in ball (0:ℂ) 1, basis i j z) = (origin i j:ℂ) := by
  rw [origin]
  split
  · subst j;exact diagonal i
  next e => rw [off_diagonal e,Complex.ofReal_zero]

@[expose] public def entry (s : ℝ) (i j : ℕ) := evaluate s (basis i j)

public lemma entry_bound (a : Scale s) (i j : ℕ) : ‖entry s i j‖ ≤ alpha*π := by
  have B (z : ℂ) (m : z ∈ ball (0:ℂ) 1) : ‖basis i j z‖ ≤ 1 := by
    rw [basis,norm_mul,norm_pow,norm_pow,Complex.norm_conj]
    have b := (mem_ball_zero_iff.mp m).le
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) b)).trans (pow_le_one₀ (norm_nonneg _) b)
  simpa only [one_mul,entry] using (control a B).2

public theorem entry_equation (a : Scale s) (i j : ℕ) :
    HasSum (fun v ↦ (discount 4 v:ℂ)*evaluate s (basis i j ∘ insert s v))
      (entry s i j - (origin i j:ℂ)) := by
  rw [← integral_basis]
  exact identity a (continuous_basis _ _).continuousOn

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
