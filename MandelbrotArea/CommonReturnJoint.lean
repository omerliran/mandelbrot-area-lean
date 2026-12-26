module

public import MandelbrotArea.CommonReturnTests
public import MandelbrotArea.CommonReturnConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Connectivity of the common part for limits of the same entire returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

open Envelope

/-- Although the two limiting germs need only be defined on their
respective sources, their entire approximants still exclude a hole
in the union. -/
public theorem Along.joint (l : Along u R f E) (t : Along u R g U)
    (a : Model f E V) (b : Model g U W) (d : ∀ i, Differentiable ℂ (R i)) :
    IsPreconnected (filled f E ∩ filled g U) := by
  have r := t.tested l b a d
  rw [union_comm] at r
  have h := (Family.single (l.tested t a b d)).union (Family.single r)
  apply Envelope.inter a.compact a.connected.2 b.compact b.connected.2
  apply h.full
  intro x z F p L q e
  exact z F p L q (fun _ w => w F p L q e)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
