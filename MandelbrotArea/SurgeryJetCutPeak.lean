module

public import MandelbrotArea.SurgeryJetCutShape
public import MandelbrotArea.SurgeryJetCutSphere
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
# A nearby zero forces a coefficient excess in a finite range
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
public theorem finite_peak (a : ∀ y, AnalyticAt ℂ f y) (v : f 0 ≠ 0)
    (p : 0 < s) (q : s < 1) (j : 0 ≤ L)
    (b : ∀ z ∈ sphere (0:ℂ) s, ‖f z‖ ≤ ‖f 0‖ * Real.exp (L/(1-s)^2/2))
    (u : ‖x‖ ≤ t) (w : t < s) (e : f x = 0)
    (g : (Real.exp (7*L/(2*(1-s)^2))+1)*(t/s)^(n+1) < 1) :
    ∃ i < n, spike f L i := by
  by_contra! d
  have y := high (n:=n+1) (f:=fun z ↦ corrected f n z - f 0)
    (fun z ↦ (corrected_an (a z) n).sub analyticAt_const)
    (fun i l ↦ residual_coeff (a 0) v (Nat.le_of_lt_succ l)) p
    (fun z m ↦ residual_size p q j d m (b z m)) (u.trans w.le)
  rw [corrected,e,zero_mul,zero_sub,norm_neg,mul_assoc] at y
  have r := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) p.le)
    (div_le_div_of_nonneg_right u p.le) (n+1)
  exact (not_lt_of_ge y) ((mul_lt_mul_of_pos_left
    ((mul_le_mul_of_nonneg_left r (by positivity)).trans_lt g) (norm_pos_iff.mpr v)).trans_eq
    (mul_one _))
end JetCut

end
end MandelbrotArea.Periods.Surgery
