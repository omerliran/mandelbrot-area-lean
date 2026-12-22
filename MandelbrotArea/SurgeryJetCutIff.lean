module

public import MandelbrotArea.SurgeryJetCutSound
public import MandelbrotArea.SurgeryJetCutDisk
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
# The exact zero test at every strict radius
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
/-- For any fixed upper bound, not just the sharp mean, one of the
logarithmic derivative estimates fails exactly when the disk has a zero. -/
public theorem iff_zero (d : Differentiable ℂ f) (p : 0 < R) (v : f c ≠ 0)
    (h : Continuous U) (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (j : 0 ≤ L) (l : (∫ z in ball c R, U z) ≤ R^2*π*L) :
    (∃ i, spike (pull f c R) L i) ↔ ∃ a ∈ ball c R, f a = 0 := by
  constructor
  · rintro ⟨i,y⟩
    exact detects d p h b l y
  rintro ⟨a,u,e⟩
  let t := dist a c/R
  have k : 0 ≤ t := div_nonneg dist_nonneg p.le
  have q : t < 1 := (div_lt_one p).mpr (mem_ball.mp u)
  obtain ⟨s,m,r⟩ := exists_between q
  obtain ⟨n,w⟩ := budget_exists m (k.trans_lt m) L
  have x : dist a c ≤ t*R := (div_mul_cancel₀ _ p.ne').symm.le
  obtain ⟨i,_,z⟩ := complete d p v h b j l x e k m r w
  exact ⟨i,z⟩
end JetCut

end
end MandelbrotArea.Periods.Surgery
