module

public import MandelbrotArea.FoldResidueCollapse
import Mathlib.Tactic.TFAE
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# When the comparison requires a vanishing central radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

/-- Absolute separation necessarily tends to zero along the periods.
A comparison to the central radius is essential. -/
public theorem small (s : InfiniteReturns c) (e : 0 < ε) :
    ∀ᶠ q in atTop, HasLevel c q → separation c q < ε := by
  obtain ⟨_,_,D⟩ := Renorm.Contraction.Carve.uniform_return
  obtain ⟨i,a,_⟩ := (D c s ε e).exists
  filter_upwards [eventually_gt_atTop (i+1)] with q v H
  obtain ⟨U,V,h⟩ := H
  have z : (0:ℂ) ∈ orbitSet c := subset_closure ⟨0,rfl⟩
  have k : critical i c ∈ rest c q :=
    subset_closure ⟨i,fun T ↦ v.not_ge (Nat.le_of_dvd (Nat.succ_pos _) T),rfl⟩
  have A := (fence_iff s).mp (separation_attained s h).2.1 _ k 0 z
  rw [add_zero] at A
  exact A.trans_lt a

public theorem vanishing (s : InfiniteReturns c) (h : ¬Collapse c) (e : 0 < ε) :
    ∀ᶠ q in atTop, HasLevel c q → radius c q < ε := by
  unfold Collapse at h
  push Not at h
  obtain ⟨k,δ,d,D⟩ := h
  obtain ⟨N,T⟩ := eventually_atTop.1 (small s (by positivity : 0 < δ*ε^k))
  filter_upwards [eventually_ge_atTop N,D] with q v Z H
  obtain ⟨p,b,y,x⟩ := Z H
  by_contra! f
  exact (T p (v.trans b.le) y).not_ge
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le f k) d.le).trans x)
end FoldResidue
end
end MandelbrotArea.Periods
