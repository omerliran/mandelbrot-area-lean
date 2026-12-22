module

public import MandelbrotArea.SurgeryJetCutRemove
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
# Attenuation of an analytic function after a gap at zero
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
public theorem shift_zero (a : ∀ z, AnalyticAt ℂ f z)
    (p : ∀ i < n, coeff f i = 0) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z, f z = z^n * g z := by
  induction n generalizing f with
  | zero => exact ⟨f,a,fun _ ↦ by simp⟩
  | succ n ih =>
    have b : ∀ i < n, coeff (dslope f 0) i = 0 := by
      intro i h
      rw [Reversion.divided (a 0),p (i+1) (Nat.succ_lt_succ h)]
    obtain ⟨g,u,v⟩ := ih (fun z ↦ (a z).dslope) b
    refine ⟨g,u,fun z ↦ ?_⟩
    have d := sub_smul_dslope f 0 z
    have m : f 0 = 0 := by rw [← Reversion.zero f,p 0 (Nat.succ_pos _)]
    rw [m,sub_zero,sub_zero,smul_eq_mul,v] at d
    rw [← d,pow_succ']
    ring

public lemma high (a : ∀ z, AnalyticAt ℂ f z) (p : ∀ i < n, coeff f i = 0)
    (h : 0 < s) (v : ∀ z ∈ sphere (0:ℂ) s, ‖f z‖ ≤ B) (u : ‖z‖ ≤ s) :
    ‖f z‖ ≤ B * (‖z‖/s)^n := by
  obtain ⟨g,aG,b⟩ := shift_zero a p
  have d : Differentiable ℂ g := fun x ↦ (aG x).differentiableAt
  have t : ‖g z‖ ≤ B/s^n := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) s) isBounded_ball d.diffContOnCl ?_ ?_
    · rw [frontier_ball _ h.ne']
      intro w m
      have i := v w m
      rw [b,norm_mul,norm_pow,mem_sphere_zero_iff_norm.mp m,mul_comm] at i
      exact (le_div_iff₀ (by positivity)).mpr i
    rw [closure_ball _ h.ne']
    exact mem_closedBall_zero_iff.mpr u
  rw [b,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
  rw [div_pow]
  ring
end JetCut

end
end MandelbrotArea.Periods.Surgery
