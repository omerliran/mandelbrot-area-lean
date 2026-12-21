module

public import MandelbrotArea.TraceDirectionalAction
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# An explicit cutoff equal to squared modulus near the filled sets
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
namespace Directional
open Weak Green
variable {μ τ : Space} {φ ψ : P → ℝ} {e a p : P}
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {V : Family}

@[expose] public def diskCut : ContDiffBump (0:ℂ) :=
  ⟨5/2,11/4,by norm_num,by norm_num⟩

@[expose] public def test (p : P) := diskCut p.1 * diskCut p.2 * ‖p.2‖^2

public lemma test_smooth : ContDiff ℝ 2 test := by
  have A : ContDiff ℝ 2 (diskCut : ℂ → ℝ) := diskCut.contDiff (n:=2)
  exact ((A.comp contDiff_fst).mul (A.comp contDiff_snd)).mul (contDiff_snd.norm_sq ℝ)

public lemma test_eq (u : ‖p.1‖ ≤ 5/2) (v : ‖p.2‖ ≤ 5/2) : test p = ‖p.2‖^2 := by
  rw [test,diskCut.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr u),
    diskCut.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr v),one_mul,one_mul]

public lemma test_support : tsupport test ⊆ closedBall (0:P) (11/4) := by
  apply closure_minimal _ isClosed_closedBall
  intro p u
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
  have Z {x : ℂ} (b : 11/4 < ‖x‖) : diskCut x = 0 :=
    diskCut.zero_of_le_dist (by rw [dist_zero_right];exact b.le)
  constructor
  · by_contra! a
    exact u (by simp [test,Z a])
  by_contra! a
  exact u (by simp [test,Z a])

public lemma test_compact : HasCompactSupport test :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) test_support

public lemma test_vanish (ψ : P → ℝ) (H : tsupport ψ ⊆ closedBall (0:P) (11/4))
    (a b k d : P) (l : 3 ≤ ‖p.1‖) : mix a b k d ψ p = 0 := by
  have U : p ∉ tsupport ψ := by
    intro r
    have v := mem_closedBall_zero_iff.mp (H r)
    rw [Prod.norm_def,max_le_iff] at v
    linarith only [v.1,l]
  have E (e : P) : second e ψ p = 0 :=
    image_eq_zero_of_notMem_tsupport fun q ↦ U (second_support e ψ q)
  simp only [mix,pair,E,add_zero,sub_zero]
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
