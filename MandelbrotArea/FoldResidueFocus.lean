module

public import MandelbrotArea.FoldResidueEquivalence
import Mathlib.Tactic.TFAE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Force a fixed near-opposite return at any prescribed central level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

/-- For each requested period we may take one fixed lag divisible
by it, and require both starting times to be returns at that period. -/
public theorem focus (s : InfiniteReturns c) (h : Level c q U V₀)
    (w : ∀ δ : ℝ, 0 < δ → ¬ Tail c k δ) (e : 0 < ε) :
    ∃ l : ℕ, 0 < l ∧ q ∣ l ∧ ∃ᶠ i in atTop, q ∣ i+1 ∧
      ‖critical i c+critical (i+l) c‖ < ε*‖critical i c‖^k := by
  obtain ⟨r,t,H⟩ := fences s h
  let δ := min ε (r/2^k)
  have d : 0 < δ := by unfold δ;positivity
  have D := w δ d
  unfold Tail at D
  push Not at D
  obtain ⟨l,lp,P⟩ := D
  have I : ∃ᶠ i in atTop, q ∣ l ∧ q ∣ i+1 ∧
      ‖critical i c+critical (i+l) c‖ < ε*‖critical i c‖^k := by
    refine P.mono fun i A ↦ ?_
    have R : δ*‖critical i c‖^k ≤ r :=
      (mul_le_mul (min_le_right _ _) (pow_le_pow_left₀
        (norm_nonneg _) (critical_bound s.exceptional_mem.1 i) k)
        (by positivity) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    obtain ⟨a,b⟩ := H _ _ (A.trans_le R)
    rw [show i+l+1=i+1+l by omega,Nat.dvd_add_right a] at b
    exact ⟨b,a,A.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))⟩
  exact ⟨l,lp,I.exists.choose_spec.1,I.mono fun _ a ↦ a.2⟩
end FoldResidue
end
end MandelbrotArea.Periods
