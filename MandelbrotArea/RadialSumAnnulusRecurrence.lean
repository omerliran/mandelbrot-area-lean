module

public import MandelbrotArea.RadialSumAnnulusCosine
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Eliminating the zeroth moment from the input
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

/-- Shifted Chebyshev transform applied directly to a sequence of moments. -/
@[expose] public def combine (F : ℕ → ℝ) (k : ℕ) :=
  (145/143)*F k - (288/143)*F (k+1)

@[expose] public def mix (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => F
  | 1 => combine F
  | n+2 => fun k ↦ 2*combine (mix F (n+1)) k - mix F n k

public theorem depends {F G : ℕ → ℝ} (h : ∀ i, k ≤ i → i ≤ k+n → F i = G i) :
    mix F n k = mix G n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact h _ le_rfl (by omega)
  | one => rw [mix,mix,combine,combine,h k le_rfl (by omega),h (k+1) (by omega) le_rfl]
  | more n u v =>
    simp only [mix,combine]
    rw [v (k:=k) (fun i a b ↦ h i a (by omega)),
      v (k:=k+1) (fun i a b ↦ h i (by omega) (by omega)),
      u (k:=k) (fun i a b ↦ h i a (by omega))]

/-- Discard the zeroth moment before applying the recurrence. -/
@[expose] public def omitZero (F : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else F k

public lemma first_row (F : ℕ → ℝ) (n : ℕ) :
    mix F n 0 = wave 0 n*F 0 + mix (omitZero F) n 0 := by
  have b (j : ℕ) : mix F j 1 = mix (omitZero F) j 1 :=
    depends (fun i a _ ↦ by rw [omitZero,ite_eq_right (by omega : i ≠ 0)])
  induction n using Nat.twoStepInduction with
  | zero => simp [mix,wave,omitZero]
  | one => simp [mix,wave,omitZero,combine,axis,sub_eq_add_neg]
  | more n u v =>
    simp only [mix,combine,Nat.zero_add,u,v,b,wave,axis]
    ring

/-- A finite linear combination of the entries numbered 1 through n. -/
@[expose] public def extract (F : ℕ → ℝ) (n : ℕ) :=
  -mix (omitZero F) n 0 / wave 0 n

public theorem extract_congr {F G : ℕ → ℝ} (h : ∀ i, 0 < i → i ≤ n → F i = G i) :
    extract F n = extract G n := by
  unfold extract
  have u : mix (omitZero F) n 0 = mix (omitZero G) n 0 := by
    apply depends
    intro i _ l
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rfl
    simp only [omitZero,ite_eq_right p.ne',h i p (by omega)]
  rw [u]

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
