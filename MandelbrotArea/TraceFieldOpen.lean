module

public import MandelbrotArea.TraceFieldMajor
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
# Passage to arbitrary open sets in the test region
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

public lemma minorants (v : IsOpen O) :
    ∃ f : ℕ → P → ℝ, (∀ n, ContDiff ℝ 2 (f n)) ∧ (∀ n, Function.support (f n) ⊆ O) ∧
    (∀ n p, f n p ∈ Icc 0 1) ∧ ∀ p ∈ O,
      Tendsto (fun n ↦ f n p) atTop (𝓝 1) := by
  obtain ⟨g,e,u,b⟩ := v.exists_contDiff_support_eq (n:=2)
  refine ⟨fun n p ↦ 1-(1-g p)^n,fun n ↦ contDiff_const.sub
    ((contDiff_const.sub u).pow n),?_,?_,?_⟩
  · intro n p hp
    rw [← e]
    intro h
    exact hp (by simp [h])
  · intro n p
    have h := b (mem_range_self p)
    have A := sub_nonneg.mpr h.2
    exact ⟨sub_nonneg.mpr (pow_le_one₀ A (sub_le_self _ h.1)),sub_le_self _ (pow_nonneg A _)⟩
  intro p h
  have D : g p ≠ 0 := mem_support.mp (e.symm ▸ h)
  have s := b (mem_range_self p)
  have T := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr s.2)
    (sub_lt_self _ (lt_of_le_of_ne s.1 D.symm))
  simpa using T.const_sub 1

public theorem open_bound (H : System μ V) (e : P) (v : IsOpen O) (a : closure O ⊆ window) :
    (∫⁻ p in next ⁻¹' O, ENNReal.ofReal (cost μ V (pull e) p) ∂vert V) ≤
      (result V e : Measure P) O := by
  obtain ⟨f,g,m,y,t⟩ := minorants v
  let L (n : ℕ) (p : P) := ENNReal.ofReal (cost μ V (pull e) p * f n (next p))
  have B (n : ℕ) : Measurable (L n) :=
    ((measurable_cost μ V e).mul ((g n).continuous.comp regular_next.continuous).measurable).ennreal_ofReal
  have X (n : ℕ) : (∫⁻ p in next ⁻¹' O, L n p ∂vert V) ≤ (result V e : Measure P) O :=
    upper H e (g n) ((closure_mono (m n)).trans a) v.measurableSet
      (subset_closure.trans a) (y n) (m n)
  refine le_trans ?_ ((lintegral_liminf_le (u:=atTop) B
    (μ:=(vert V).restrict (next ⁻¹' O))).trans ?_)
  · apply setLIntegral_mono' (v.measurableSet.preimage regular_next.continuous.measurable)
    intro p hp
    have d := (t (next p) hp).const_mul (cost μ V (pull e) p)
    rw [mul_one] at d
    exact (ENNReal.tendsto_ofReal d).liminf_eq.symm.le
  exact liminf_le_of_le (h:=fun _ w ↦ by
    obtain ⟨n,hn⟩ := w.exists
    exact hn.trans (X n))
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
