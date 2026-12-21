module

public import MandelbrotArea.RadialSumAnnulusRecurrence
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
# A bounded oscillatory integral for the full transformed sequence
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

variable {F G : ℂ → ℝ}

@[expose] public def Represents (F : ℂ → ℝ) (x : ℝ) : Prop :=
  IntegrableOn F rest ∧ (∫ c in rest, F c) = x

public lemma Represents.mul (a : Represents F x) (r : ℝ) :
    Represents (fun z ↦ r*F z) (r*x) :=
  ⟨a.1.const_mul r,by rw [integral_const_mul,a.2]⟩

public lemma Represents.sub (a : Represents F x) (b : Represents G y) :
    Represents (fun z ↦ F z - G z) (x-y) :=
  ⟨a.1.sub b.1,by rw [integral_sub a.1 b.1,a.2,b.2]⟩

public lemma combine_integral {X : ℕ → ℝ}
    (a : Represents (fun z ↦ F z * weight z ^ k) (X k))
    (b : Represents (fun z ↦ F z * weight z ^ (k+1)) (X (k+1))) :
    Represents (fun z ↦ axis (weight z) * F z * weight z ^ k) (combine X k) := by
  have h := (a.mul (145/143)).sub (b.mul (288/143))
  have e : (fun z ↦ axis (weight z) * F z * weight z ^ k) =
      fun z ↦ (145/143)*(F z * weight z ^ k)-(288/143)*(F z * weight z ^ (k+1)) := by
    ext z
    unfold axis
    ring
  rw [e]
  exact h

public theorem mix_integral (n k : ℕ) :
    Represents (fun z ↦ wave (weight z) n * weight z ^ k) (mix moment n k) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    simp only [wave,one_mul,mix]
    exact ⟨integrable k,rfl⟩
  | one =>
    have a (j : ℕ) : Represents (fun z ↦ 1 * weight z ^ j) (moment j) := by
      simp only [one_mul]
      exact ⟨integrable j,rfl⟩
    have h := combine_integral (F:=fun _ ↦ 1) (X:=moment) (a k) (a (k+1))
    simpa only [wave,mul_one,mix] using h
  | more n u v =>
    have h := ((combine_integral (F:=fun z ↦ wave (weight z) (n+1))
      (X:=mix moment (n+1)) (v k) (v (k+1))).mul 2).sub (u k)
    simp only [wave,mix,sub_mul,mul_assoc] at h ⊢
    exact h

public theorem mix_bound (n : ℕ) : |mix moment n 0| ≤ moment 0 := by
  rw [← (mix_integral n 0).2,zero,← Real.norm_eq_abs]
  simp only [pow_zero,mul_one]
  refine (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr rest_finite)
    (C:=1) ?_).trans_eq (one_mul _)
  intro c h
  rw [Real.norm_eq_abs]
  exact wave_inside (weight_bounds h).1 (weight_bounds h).2 n

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
