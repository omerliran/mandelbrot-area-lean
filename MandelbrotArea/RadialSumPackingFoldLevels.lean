module

public import MandelbrotArea.RadialSumPackingFoldContraction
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
# Summing every generation in the full area norm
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

/-- Total energy of every path of a fixed length. -/
@[expose] public def level (s : ℝ) : ℕ → (ℂ → ℂ) → ℝ
  | 0,f => cost f
  | n+1,f => ∑' v, level s n (child s v f)

public lemma level_nn (s : ℝ) (n : ℕ) (f : ℂ → ℂ) : 0 ≤ level s n f := by
  induction n generalizing f with
  | zero => exact cost_nn _
  | succ n ih =>
    rw [level]
    exact tsum_nonneg (fun _ ↦ ih _)

public theorem growth (a : Scale s) (g : Good f) (n : ℕ) :
    level s n f ≤ factor s ^ n * cost f := by
  induction n generalizing f with
  | zero => rw [level,pow_zero,one_mul]
  | succ n ih =>
    have p := pow_nonneg (factor_nn s) n
    have H := contraction a g
    have F (v : Turn) := ih (good_child a v g)
    have V := H.1.mul_left (factor s ^ n)
    have T := Summable.of_nonneg_of_le (fun _ ↦ level_nn _ _ _) F V
    rw [level,pow_succ,mul_assoc]
    refine (T.tsum_le_tsum F V).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left H.2 p

public lemma part (a : Scale s) (g : Good f) (n : ℕ) :
    Summable (fun v ↦ level s n (child s v f)) :=
  Summable.of_nonneg_of_le (fun _ ↦ level_nn _ _ _)
    (fun v ↦ growth a (good_child a v g) n) ((contraction a g).1.mul_left _)

@[expose] public def potential (s : ℝ) (f : ℂ → ℂ) := ∑' n, level s n f
@[expose] public def cap (s : ℝ) := (1-factor s)⁻¹

public lemma total (a : Scale s) (e : 1 < s) (g : Good f) :
    Summable (fun n ↦ level s n f) ∧ potential s f ≤ cap s * cost f := by
  have t := (hasSum_geometric_of_lt_one (factor_nn s) (factor_lt e)).mul_right (cost f)
  have u := Summable.of_nonneg_of_le (fun _ ↦ level_nn _ _ _) (growth a g) t.summable
  exact ⟨u,(u.tsum_le_tsum (growth a g) t.summable).trans_eq t.tsum_eq⟩

public lemma positive (s : ℝ) (f : ℂ → ℂ) : 0 ≤ potential s f :=
  tsum_nonneg fun _ ↦ level_nn _ _ _

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
