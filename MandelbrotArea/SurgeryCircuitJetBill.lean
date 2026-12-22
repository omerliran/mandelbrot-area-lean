module

public import MandelbrotArea.SurgeryCircuitJetWitness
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

/-!
# A one-return integral criterion to find roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Cost of locating a root, using just the shorter orbit. -/
@[expose] public def bill (c : ℂ) (n : ℕ) (z : ℂ) :=
  Real.log (max 1 (‖critical n z‖^2/‖critical n c‖^2))

public lemma bill_cont (c : ℂ) (n : ℕ) : Continuous (bill c n) := by
  have u := (critical_entire n).continuous
  unfold bill
  apply Continuous.log _ (fun _ ↦ by positivity)
  fun_prop

public theorem find (v : critical n c ≠ 0) (p : 0 < R)
    (l : ((m:ℝ)+1)*((m:ℝ)+3)*(∫ z in ball c R, bill c n z) <
      R^2*π*‖logarithmic (pull (critical n) c R) m‖) :
    ∃ a : ℂ, dist c a < R ∧ critical n a = 0 := by
  have u (z : ℂ) (_ : z ∈ ball c R) :
      ‖critical n z‖^2 ≤ ‖critical n c‖^2 * Real.exp (bill c n z) ∧ 0 ≤ bill c n z := by
    unfold bill
    rw [Real.exp_log (by positivity),mul_comm]
    exact ⟨(div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr v))).mp (le_max_right ..),
      Real.log_nonneg (le_max_left ..)⟩
  obtain ⟨a,h,d⟩ := witness (critical_entire _) (bill_cont _ _) p u l
  exact ⟨a,(dist_comm ..).trans_lt (mem_ball.mp h),d⟩

public theorem first_find (v : critical n c ≠ 0) (p : 0 < R)
    (l : 3*(∫ z in ball c R, bill c n z) <
      R^2*π*(R*‖deriv (critical n) c‖ / ‖critical n c‖)) :
    ∃ a : ℂ, dist c a < R ∧ critical n a = 0 := by
  apply find (m:=0) v p
  rw [first (critical_entire _ _) p]
  simpa using l
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
