module

public import MandelbrotArea.RadialSumWindowPrimitive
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
# Bergman control uniform over finite coordinate sets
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

/-- Exact energy of a coordinate projection in the Bergman norm. -/
public theorem projected (F : Finset ℕ) (u : ℕ → ℂ) :
    cost (primitive F u) = ∑ i ∈ F, π * ‖u i‖^2/(i+1:ℝ) := by
  apply Complex.ofReal_injective
  rw [← density_integral (admissible F u).analytic,Complex.ofReal_sum]
  simp_rw [squared]
  let W := fun x : ℕ × ℕ ↦ fun z ↦ (u x.1*conj (u x.2))*basis x.1 x.2 z
  have A (x : ℕ × ℕ) (_ : x ∈ F ×ˢ F) : IntegrableOn (W x) (ball 0 1) volume :=
    local_integrable (continuous_const.mul (continuous_basis _ _)).continuousOn
  rw [integral_finsetSum _ A,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i m
  rw [Finset.sum_eq_single_of_mem i m]
  · simp only [W,integral_const_mul,diagonal,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_div]
    ring
  · intro j _ e
    simp only [W,integral_const_mul,off_diagonal e.symm,mul_zero]

@[expose] public def cut (F : Finset ℕ) (U : ↑components) :=
  primitive F (modes U)

public lemma mode_energy (U : ↑components) :
    HasSum (fun i : ℕ ↦ π * ‖modes U i‖^2/(i+1:ℝ)) (volume.real U.val) := by
  have A := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  have E : centerTerm (central U) 0 = 0 := by simp [centerTerm]
  simpa only [Finset.sum_range_one,E,sub_zero,modes_term] using A

public lemma cut_le (F : Finset ℕ) (U : ↑components) :
    cost (cut F U) ≤ volume.real U.val := by
  rw [cut,projected,← (mode_energy U).tsum_eq]
  exact (mode_energy U).summable.sum_le_tsum F (fun _ _ ↦ by positivity)

public lemma cap_nn (e : 1 < s) : 0 ≤ cap s :=
  inv_nonneg.mpr (sub_nonneg.mpr (factor_lt e).le)

public lemma cut_total (a : Scale s) (e : 1 < s) (F : Finset ℕ) (U : ↑components) :
    potential s (cut F U) ≤ cap s*volume.real U.val :=
  (total a e (admissible _ _)).2.trans (mul_le_mul_of_nonneg_left (cut_le F U) (cap_nn e))
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
