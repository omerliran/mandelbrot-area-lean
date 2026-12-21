module

public import MandelbrotArea.TraceSlopeChain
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

/-!
# Open sets of initial slopes covering the good region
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
namespace Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p : P} {I : Filter ℕ}

@[expose] public def patch (h : ℕ) (w : ℂ) (ε : ℝ) :=
  Wide.domain ∩ ({p : P | Confined p.1 p.2 (2*depth h)}ᶜ ∪
    ⋃ i : Slot h, Pass h i ∩ {p : P |
      ‖response p.1 p.2 (length h i) + w * mulAt p.1 p.2 (length h i)‖ <
        ε * ‖mulAt p.1 p.2 (length h i)‖})

public lemma patch_open (h : ℕ) (w : ℂ) (ε : ℝ) : IsOpen (patch h w ε) := by
  have A : IsClosed {p : P | Confined p.1 p.2 (2*depth h)} := by
    simp only [Confined,ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le (joint i).norm continuous_const
  refine Wide.domain_open.inter (A.isOpen_compl.union (isOpen_iUnion fun i ↦
    (pass_open h i).inter ?_))
  exact isOpen_lt ((Tube.horizontal (length h i)).add
    (continuous_const.mul (vertical _))).norm (continuous_const.mul (vertical _).norm)

public lemma covered (h : ℕ) (e : 0 < ε) :
    Wide.domain ∩ Gate h ⊆ ⋃ w : ℂ, patch h w ε := by
  rintro p ⟨d,a|a⟩
  · exact mem_iUnion.mpr ⟨0,d,Or.inl a⟩
  obtain ⟨i,f⟩ := mem_iUnion.mp a
  let m := length h i
  have b : 1 < loss h (order h i) * ‖mulAt p.1 p.2 m‖ := f.1.2.1
  have u := pos_of_mul_pos_right (one_pos.trans b) (loss_pos ..).le
  refine mem_iUnion.mpr ⟨-response p.1 p.2 m / mulAt p.1 p.2 m,d,
    Or.inr (mem_iUnion.mpr ⟨i,f,?_⟩)⟩
  change ‖response p.1 p.2 m + -response p.1 p.2 m / mulAt p.1 p.2 m *
    mulAt p.1 p.2 m‖ < _
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp u),add_neg_cancel,norm_zero]
  exact mul_pos e u
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
