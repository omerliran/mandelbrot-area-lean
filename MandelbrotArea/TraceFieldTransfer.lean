module

public import MandelbrotArea.TraceFieldOpen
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Transport of the square error on arbitrary measurable sets
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Field
open Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

variable {φ ψ : P → ℝ} {G G' : ℕ → P → ℝ} {A₀ A₁ : P → ℝ} {d₀ : P → P}

@[expose] public def patch := ball (0:ℂ) (5/2) ×ˢ ball (0:ℂ) 3

public lemma patch_open : IsOpen patch := isOpen_ball.prod isOpen_ball

public lemma patch_sub : closure patch ⊆ window := by
  have S : closure patch ⊆ closedBall (0:ℂ) (5/2) ×ˢ closedBall (0:ℂ) 3 :=
    closure_minimal (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
      (isClosed_closedBall.prod isClosed_closedBall)
  intro p t
  have h := S t
  exact ⟨⟨closedBall_subset_closedBall (by norm_num : (5:ℝ)/2 ≤ 4) h.1,
    closedBall_subset_closedBall (by norm_num : (3:ℝ) ≤ 4) h.2⟩,
    closedBall_subset_ball (by norm_num : (5:ℝ)/2 < 3) h.1⟩

public theorem local_bound (H : System μ V) (e : P) (a : K ⊆ patch) :
    (∫⁻ p in next ⁻¹' K, ENNReal.ofReal (cost μ V (pull e) p) ∂vert V) ≤
      (result V e : Measure P) K := by
  by_contra! w
  obtain ⟨U,d,v,r⟩ := K.exists_isOpen_lt_of_lt _ w
  have L := open_bound H e (v.inter patch_open)
    ((closure_mono inter_subset_right).trans patch_sub)
  have S : next ⁻¹' K ⊆ next ⁻¹' (U ∩ patch) := preimage_mono (subset_inter d a)
  exact (lt_irrefl _) (((lintegral_mono_set S).trans
    (L.trans (measure_mono inter_subset_left))).trans_lt r)

public theorem transfer (H : System μ V) (e : P) (b : MeasurableSet K) (a : K ⊆ patch) :
    (∫⁻ p in next ⁻¹' K, ENNReal.ofReal (‖e.2-e.1*(1+2*p.2*Form.slope μ V p)‖^2) ∂vert V) ≤
      ∫⁻ p in K, ENNReal.ofReal (‖e.2-e.1*Form.slope μ V p‖^2) ∂vert V := by
  have T := local_bound H e a
  rw [result_eq,Form.on_sets H e b
    (((a.trans subset_closure).trans patch_sub).trans inter_subset_right)] at T
  have D (p : P) : cost μ V (pull e) p =
      ‖e.2-e.1*(1+2*p.2*Form.slope μ V p)‖^2 := by
    simp only [cost,pull]
    congr 2
    ring
  simp_rw [D] at T
  exact T
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
