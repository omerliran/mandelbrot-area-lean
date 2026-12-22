module

public import MandelbrotArea.SurgeryJetCutIff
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
# Explicit finite detection for each critical return polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace JetCut
open Real (circleAverage)
open CircuitJet
open RadialSum.LogMean.Variance (monomial)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma bill_spec (v : critical n c ≠ 0) (z : ℂ) :
    ‖critical n z‖^2 ≤ ‖critical n c‖^2 * Real.exp (bill c n z) ∧ 0 ≤ bill c n z := by
  unfold bill
  rw [Real.exp_log (by positivity),mul_comm]
  exact ⟨(div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr v))).mp (le_max_right ..),
    Real.log_nonneg (le_max_left ..)⟩

public theorem return_iff (v : critical n c ≠ 0) (p : 0 < R)
    (j : 0 ≤ L) (l : (∫ z in ball c R, bill c n z) ≤ R^2*π*L) :
    (∃ i, spike (pull (critical n) c R) L i) ↔
      ∃ a ∈ ball c R, critical n a = 0 :=
  iff_zero (critical_entire n) p v (bill_cont c n) (fun z _ ↦ bill_spec v z) j l

public theorem half_disk (v : critical n c ≠ 0) (p : 0 < R)
    (j : 0 ≤ L) (l : (∫ z in ball c R, bill c n z) ≤ R^2*π*L)
    (e : critical n a = 0) (w : dist a c ≤ R/2) :
    ∃ i < ⌈3+168*L⌉₊, spike (pull (critical n) c R) L i := by
  apply complete (a:=a) (t:=1/2) (s:=3/4) (critical_entire n) p v (bill_cont c n)
    (fun z _ ↦ bill_spec v z) j l (by linarith) e (by norm_num) (by norm_num) (by norm_num)
  have t := Nat.le_ceil (3+168*L)
  generalize (⌈3+168*L⌉₊ : ℕ) = N at *
  norm_num
  linarith only [t]
end JetCut

end
end MandelbrotArea.Periods.Surgery
