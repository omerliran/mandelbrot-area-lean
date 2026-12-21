module

public import MandelbrotArea.RadialSumPackedGenuine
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
# Finite expressions at an arbitrary individual attachment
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

public lemma turn_alg (v : Turn) : IsAlgebraic ℚ v.val := by
  apply isAlgebraic_iff_isIntegral.mpr
  apply IsIntegral.of_pow (zero_lt_one.trans v.property)
  rw [pow_orderOf_eq_one]
  exact isIntegral_one

public lemma named_discount (n : ℕ) (v : Turn) : Named (discount n v:ℂ) := by
  have p : 0 < orderOf v.val := zero_lt_one.trans v.property
  rw [discount,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
  exact named_div named_one (named_pow (named_nat _) _) (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.ne'))

public lemma named_block (b : Named (s:ℂ)) (i j : ℕ) (x : ℕ × ℕ) (v : Turn) :
    Named (block s i j x v) := by
  have p : Named (radius s v:ℂ) := by
    rw [radius,Complex.ofReal_mul]
    exact named_mul b (named_discount _ _)
  have u : Named (basis i j v.val) :=
    named_mul (named_pow (named_algebraic (turn_alg v)) _) (named_pow (named_conjugate (turn_alg v)) _)
  rw [block,Complex.ofReal_sub,Complex.ofReal_one]
  exact named_mul (named_mul (named_mul u (named_pow p _))
    (named_pow (named_sub named_one p) _)) (named_mul (named_nat _) (named_nat _))

@[expose] public def incoming (s : ℝ) (e : Edge) (x : ℕ × ℕ) :=
  (discount 4 e.2:ℂ) * ((modes e.1 x.1 * conj (modes e.1 x.2)) *
    evaluate s (basis x.1 x.2 ∘ insert s e.2))

public theorem incoming_named (a : Scale s) (b : Named (s:ℂ)) (e : Edge) (x : ℕ × ℕ) :
    Named (incoming s e x) := by
  rw [incoming,expand_average a]
  refine named_mul (named_discount _ _) (named_mul
    (named_mul (named_algebraic (modes_alg _ _)) (named_conjugate (modes_alg _ _))) ?_)
  exact named_sum _ (fun y _ ↦ named_mul (named_block b _ _ y _) (finite_moment a b _ _))

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
