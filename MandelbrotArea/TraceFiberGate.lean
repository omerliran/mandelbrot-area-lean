module

public import MandelbrotArea.TraceFiberWeight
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Open finite tests controlling every suffix of a survivor
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

@[expose] public def TailTest (h : ℕ) (c z : ℂ) :=
  ∀ i : Fin (depth h+1),
    ‖mulAt c z i.val‖ < loss h 256 * ‖mulAt c z (depth h)‖

@[expose] public def Pass (h : ℕ) (i : Slot h) := {p : ℂ × ℂ |
  Ready p.1 p.2 h i ∧ (i ≠ none ∨ TailTest h p.1 p.2)}

@[expose] public def Gate (h : ℕ) :=
  {p : ℂ × ℂ | Confined p.1 p.2 (2*depth h)}ᶜ ∪ ⋃ i, Pass h i

public lemma pass_open (h : ℕ) (i : Slot h) : IsOpen (Pass h i) := by
  have D : IsOpen {p : ℂ × ℂ | TailTest h p.1 p.2} := by
    simp only [TailTest,ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (vertical j.val).norm
      (continuous_const.mul (vertical _).norm)
  unfold Pass
  rw [ofPred_and,ofPred_or]
  exact (ready_open h i).inter (isOpen_const.union D)

public lemma gate_open (h : ℕ) : IsOpen (Gate h) := by
  have A : IsClosed {p : ℂ × ℂ | Confined p.1 p.2 (2*depth h)} := by
    simp only [Confined,ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le (joint i).norm continuous_const
  exact A.isOpen_compl.union (isOpen_iUnion (pass_open h))

public theorem suffix : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ},
    Free c z → ‖c‖ ≤ 3 → Confined c z (2*depth h) →
    Clear c z (depth h) ((scale h)^120) → TailTest h c z := by
  filter_upwards [prefix_loss] with h P
  intro c z s e g v i
  let m := i.val
  have k : m ≤ depth h := Nat.le_of_lt_succ i.isLt
  let j := depth h-m
  have w : m+j = depth h := Nat.add_sub_of_le k
  have a : Confined c ((quad c)^[m] z) (depth h) := by
    intro n l
    rw [← iterate_add_apply]
    exact g _ (by omega)
  have b : Clear c ((quad c)^[m] z) j ((scale h)^120) := by
    intro n l
    rw [← iterate_add_apply]
    exact v _ (by omega)
  have d := Loose.nonzero (pow_pos (scale_pos h) _)
    (show Clear c z m ((scale h)^120) from fun n l ↦ v _ (l.trans_le k))
  have D := mul_lt_mul_of_pos_right (P (s.shift m) e a (show j ≤ depth h by omega) b) d
  rw [one_mul,mul_assoc,← Loose.chain,w] at D
  exact D
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
