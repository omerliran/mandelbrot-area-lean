module

public import MandelbrotArea.RadialSumPackedDivisors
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
# Summing every angular mode with exact order weights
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

public theorem characters (h : 3 ≤ p) (n : ℕ) :
    HasSum (fun v : Turn ↦ (discount p v:ℂ)*v.val^n) (frequency p n:ℂ) := by
  let f : Turn → ℂ := fun w ↦ (discount p w:ℂ)*w.val^n
  have e : Summable f := by
    apply Summable.of_norm_bounded (discount_sum h).summable
    intro w
    simp [f,norm_pow,unit_norm,Real.norm_of_nonneg (nn p w)]
  have b (w : Turn) : f (mirror w) = conj (f w) := by
    change ((1/(orderOf (conj w.val):ℝ)^p:ℝ):ℂ) * (conj w.val)^n = _
    rw [mirror_order]
    simp [f,discount]
  have j : HasSum (fun w ↦ conj (f w)) (∑' w, f w) := by
    refine (mirror.hasSum_iff.mpr e.hasSum).congr_fun fun w ↦ ?_
    exact (b w).symm
  have t := congrArg Complex.im (e.hasSum.unique (Complex.hasSum_conj.mp j))
  rw [Complex.conj_im] at t
  have a : (∑' w, f w).im = 0 := by linarith only [t]
  have r : (∑' w, f w).re = frequency p n := by
    exact (Complex.hasSum_re e.hasSum).unique ((cosines h n).congr_fun fun w ↦ by simp [f])
  exact e.hasSum_iff.mpr (Complex.ext r a)

public lemma angular_le (h : 3 ≤ p) (e : j ≤ i) :
    HasSum (fun v : Turn ↦ (discount p v:ℂ)*basis i j v.val)
      (frequency p (i-j+(j-i)):ℂ) := by
  rw [Nat.sub_eq_zero_of_le e,add_zero]
  refine (characters h (i-j)).congr_fun fun w ↦ ?_
  rw [basis,← map_pow,show w.val^i = w.val^(i-j)*w.val^j by
    rw [← pow_add,Nat.sub_add_cancel e],mul_assoc _ (w.val^j),unit_pair,mul_one]

public theorem angular (h : 3 ≤ p) (i j : ℕ) :
    HasSum (fun v : Turn ↦ (discount p v:ℂ)*basis i j v.val)
      (frequency p (i-j+(j-i)):ℂ) := by
  rcases le_total j i with u|u
  · exact angular_le h u
  have e : HasSum
      (fun w : Turn ↦ conj ((discount p w:ℂ)*basis j i w.val))
      (frequency p (i-j+(j-i)):ℂ) := by
    rw [Complex.hasSum_conj,Complex.conj_ofReal,Nat.add_comm]
    exact angular_le h u
  exact e.congr_fun fun w ↦ by simp [basis,mul_comm]

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
