module

public import MandelbrotArea.SurgeryJetCutPeak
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
# Soundness for any upper bound on logarithmic growth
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
/-- Every excess certifies a zero in the original open disk, including
when L is a strict overestimate. -/
public theorem detects (d : Differentiable ℂ f) (p : 0 < R)
    (h : Continuous U) (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (l : (∫ z in ball c R, U z) ≤ R^2*π*L) (y : spike (pull f c R) L i) :
    ∃ a ∈ ball c R, f a = 0 := by
  apply CircuitJet.witness (m:=i) d h p b
  refine (mul_le_mul_of_nonneg_left l (by positivity :
    0 ≤ ((i:ℝ)+1)*((i:ℝ)+3))).trans_lt ?_
  rw [show ((i:ℝ)+1)*((i:ℝ)+3)*(R^2*π*L) = R^2*π*(((i:ℝ)+1)*((i:ℝ)+3)*L) by ring]
  exact mul_lt_mul_of_pos_left y (by positivity)

public lemma budget_exists (q : t < s) (p : 0 < s) (L : ℝ) :
    ∃ n : ℕ, 1+7*L/(2*(1-s)^2) < ((n:ℝ)+1)*(1-t/s) := by
  have y := sub_pos.mpr ((div_lt_one p).mpr q)
  obtain ⟨n,v⟩ := exists_nat_gt ((1+7*L/(2*(1-s)^2))/(1-t/s))
  exact ⟨n,(div_lt_iff₀ y).mp (v.trans (lt_add_one _))⟩
end JetCut

end
end MandelbrotArea.Periods.Surgery
