module

public import MandelbrotArea.CommonReturnCommon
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
# One comparison depth for all periods and all compatible frames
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

/-- For all bounded frames over the same parameter and period, one
common survival time suffices to put the whole surviving set in the
central component of their intersection. No closeness assumption on
the two pairs of charts is imposed. -/
public theorem common_depth (b : Sizes) :
    ∃ k : ℕ, 0 < k ∧ ∀ (m n : ℕ), k ≤ n → ∀ (x : ℂ) (ψ φ ψ' φ' : ℂ → ℂ),
      Weak b m n x ψ φ → Weak b m n x ψ' φ' →
      survives m x ψ k ⊆ connectedComponentIn (ψ '' disk ∩ ψ' '' disk) 0 := by
  by_contra! bad
  choose M J hj X P Q P' Q' h h' w using fun i => bad (i+1) (by omega)
  choose Z p v using fun i => not_subset.mp (w i)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have l : Tendsto (fun i => i+1) (u : Filter ℕ) atTop :=
    (tendsto_add_atTop_nat 1).mono_left (Ultrafilter.of_le _)
  have j := tendsto_atTop_mono hj l
  obtain ⟨i,t⟩ := (common_points u j l (Eventually.of_forall h) (Eventually.of_forall h')
    (Z := Z) (Eventually.of_forall p)).exists
  exact v i t

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
