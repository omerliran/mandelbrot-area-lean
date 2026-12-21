module

public import MandelbrotArea.RadialSumPackedAngles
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
# Closed radial factors for the shifted disks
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

/-- Remove the factors of 1-r by differences of adjacent even
exponents. This is a finite recursion in the input moments. -/
@[expose] public def radialPart (s : ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0,p => frequency p n
  | h+1,p => radialPart s n h p - s*radialPart s n h (p+2)

public lemma next_weight (s : ℝ) (v : Turn) (p : ℕ) :
    discount p v * radius s v = s*discount (p+2) v := by
  rw [radius,discount,discount,discount,pow_add]
  ring

public lemma named_radial (h : 3 ≤ p) (b : Named (s:ℂ)) (n k : ℕ) :
    Named (radialPart s n k p:ℂ) := by
  induction k generalizing p with
  | zero => exact named_frequency h n
  | succ k ih =>
    rw [radialPart,Complex.ofReal_sub,Complex.ofReal_mul]
    exact named_sub (ih h) (named_mul b (ih (by omega)))

public lemma radial_sum (h : 3 ≤ p) (s : ℝ) (i j k : ℕ) :
    HasSum (fun v : Turn ↦ (discount p v:ℂ)*basis i j v.val *
      ((1-radius s v:ℝ):ℂ)^k) (radialPart s (i-j+(j-i)) k p:ℂ) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero,mul_one,radialPart]
    exact angular h i j
  | succ k ih =>
    rw [radialPart,Complex.ofReal_sub,Complex.ofReal_mul]
    refine ((ih h).sub ((ih (by omega : 3 ≤ p+2)).mul_left (s:ℂ))).congr_fun ?_
    intro v
    have T := congrArg Complex.ofReal (next_weight s v p)
    rw [Complex.ofReal_mul,Complex.ofReal_mul] at T
    rw [pow_succ,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination -basis i j v.val * (1-(radius s v:ℂ))^k * T

@[expose] public def scalar (s : ℝ) (i j n k : ℕ) : ℝ :=
  s^n * radialPart s (i-j+(j-i)) k (4+2*n)

public lemma scalar_sum (s : ℝ) (i j n k : ℕ) :
    HasSum (fun v : Turn ↦ (discount 4 v:ℂ)*basis i j v.val *
      (radius s v:ℂ)^n * ((1-radius s v:ℝ):ℂ)^k) (scalar s i j n k:ℂ) := by
  rw [scalar,Complex.ofReal_mul]
  refine ((radial_sum (by omega : 3 ≤ 4+2*n) s i j k).mul_left _).congr_fun ?_
  intro v
  have J : discount 4 v * radius s v^n = s^n * discount (4+2*n) v := by
    rw [radius,mul_pow,← show ratio v = discount 2 v from rfl,ratio_power]
    unfold discount
    rw [pow_add]
    ring
  have V := congrArg Complex.ofReal J
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow] at V
  linear_combination basis i j v.val * ((1-radius s v:ℝ):ℂ)^k * V

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
