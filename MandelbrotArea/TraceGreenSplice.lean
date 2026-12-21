module

public import MandelbrotArea.TraceWeakExterior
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

/-!
# A radial logarithm with continuous second derivative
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
namespace Green
open Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- Paste two real formulas whose values and first derivatives agree
at 1. The right formula can be singular to the left of 1. -/
public lemma join {p q p' q' : ℝ → ℝ} (H : ∀ s, HasDerivAt p (p' s) s)
    (K : ∀ s, 1 ≤ s → HasDerivAt q (q' s) s) (e : p 1 = q 1) (u : p' 1 = q' 1)
    (s : ℝ) : HasDerivAt (fun x ↦ if x ≤ 1 then p x else q x)
      (if s ≤ 1 then p' s else q' s) s := by
  rcases lt_trichotomy s 1 with l|rfl|r
  · rw [ite_eq_left l.le]
    apply (H s).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y t using ite_eq_left (le_of_lt t)
  · rw [ite_eq_left le_rfl,← hasDerivWithinAt_univ,← (show Iic (1:ℝ) ∪ Ici 1 = univ from Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · exact (H 1).hasDerivWithinAt.congr (fun _ t ↦ ite_eq_left t) (ite_eq_left le_rfl)
    · rw [u]
      refine (K 1 le_rfl).hasDerivWithinAt.congr ?_ ((ite_eq_left le_rfl).trans e)
      intro x a
      rcases (mem_Ici.mp a).eq_or_lt with rfl|t
      · exact (ite_eq_left le_rfl).trans e
      exact ite_eq_right t.not_ge
  rw [ite_eq_right r.not_ge]
  apply (K s r.le).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds r] with y t using ite_eq_right (not_le_of_gt t)

@[expose] public def profile (s : ℝ) :=
  if s ≤ 1 then s - s^2/4 - 3/4 else Real.log s / 2

@[expose] public def slope (s : ℝ) :=
  if s ≤ 1 then 1 - s/2 else s⁻¹/2

@[expose] public def curvature (s : ℝ) :=
  if s ≤ 1 then -(1/2) else (-1/s^2)/2

public lemma slope_at (s : ℝ) : HasDerivAt profile (slope s) s := by
  unfold profile slope
  refine join (p:=fun x ↦ x - x^2/4 - 3/4) (q:=fun x ↦ Real.log x / 2)
    (p':=fun x ↦ 1 - x/2) (q':=fun x ↦ x⁻¹/2) ?_ ?_ (by norm_num) (by norm_num) s
  · intro t
    have H := hasDerivAt_id' t
    convert (H.sub ((H.pow 2).div_const 4)).sub_const (3/4) using 1
    norm_num
    ring
  · intro t l
    simpa only [one_div] using
      (((hasDerivAt_id' t).log (show t ≠ 0 by linarith)).div_const 2)

public lemma curvature_at (s : ℝ) : HasDerivAt slope (curvature s) s := by
  unfold slope curvature
  refine join (p:=fun x ↦ 1 - x/2) (q:=fun x ↦ x⁻¹/2)
    (p':=fun _ ↦ -(1/2)) (q':=fun x ↦ (-1/x^2)/2) ?_ ?_ (by norm_num) (by norm_num) s
  · intro t
    exact ((hasDerivAt_id' t).div_const 2).const_sub 1
  intro t l
  exact ((hasDerivAt_id' t).inv (show t ≠ 0 by linarith)).div_const 2
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
