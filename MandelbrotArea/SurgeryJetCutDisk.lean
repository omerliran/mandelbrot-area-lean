module

public import MandelbrotArea.SurgeryJetCutCut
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
# Completeness from the logarithmic disk integral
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
public lemma pull_an (d : Differentiable ℂ f) (c : ℂ) (R : ℝ) (z : ℂ) :
    AnalyticAt ℂ (pull f c R) z :=
  (d.analyticAt _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

public lemma pull_witness (p : 0 < R) (u : dist a c ≤ t*R) (e : f a = 0) :
    ∃ x, ‖x‖ ≤ t ∧ pull f c R x = 0 := by
  refine ⟨(a-c)/(R:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,div_le_iff₀ p]
    exact u
  rw [pull,mul_div_cancel₀ _ (by exact_mod_cast p.ne' : (R:ℂ) ≠ 0),add_sub_cancel,e]

/-- Completeness on any strictly smaller disk. The cutoff does not involve
the degree or a maximum modulus hypothesis. -/
public theorem complete (d : Differentiable ℂ f) (p : 0 < R) (v : f c ≠ 0)
    (h : Continuous U) (b : ∀ z ∈ ball c R, ‖f z‖^2 ≤ ‖f c‖^2 * Real.exp (U z) ∧ 0 ≤ U z)
    (j : 0 ≤ L) (l : (∫ z in ball c R, U z) ≤ R^2*π*L)
    (u : dist a c ≤ t*R) (e : f a = 0) (k : 0 ≤ t) (r : t < s) (q : s < 1)
    (w : 1+7*L/(2*(1-s)^2) < ((n:ℝ)+1)*(1-t/s)) :
    ∃ i < n, spike (pull f c R) L i := by
  obtain ⟨x,m,y⟩ := pull_witness p u e
  have g : pull f c R 0 = f c := by simp [pull]
  refine finite_peak (pull_an d c R) (by rwa [g]) (k.trans_lt r) q j ?_ m r y (stop k r j w)
  intro z h₀
  rw [g]
  exact sphere_bound d.analyticAt p v h q b l (mem_sphere_zero_iff_norm.mp h₀).le
end JetCut

end
end MandelbrotArea.Periods.Surgery
