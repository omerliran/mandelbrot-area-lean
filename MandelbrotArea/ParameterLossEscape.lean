module

public import MandelbrotArea.ParameterLossNearest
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
# Uniform zero-free parameter neighborhoods at all late times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

public lemma recover (hR : 0 < R) (s : -Real.log R ≤ A) (t : A / √n < ε)
    (p : 0 < n) :
    Real.exp (-(ε*√n)) < R := by
  rw [← Real.exp_log hR,Real.exp_lt_exp]
  linarith only [s,(div_lt_iff₀ (by positivity : 0 < √(n:ℝ))).mp t]

public theorem uniform :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.exp (-(ε*√n)) < cap n c ∧
      Real.exp (-(ε*√n)) < proximity c (n-1) := by
  filter_upwards [growth,nearest,Window.polynomial] with c a b d hc ε p
  filter_upwards [(a hc).eventually (gt_mem_nhds p),
    (b hc).eventually (gt_mem_nhds p),d,eventually_gt_atTop 0] with n s t v w
  exact ⟨recover (positive hc n) le_rfl s w,
    recover (transfer hc v w).1 (le_max_right _ _) t w⟩

public theorem clear (h : R < proximity c (n-1)) (hy : y ∈ closedBall c R)
    (v : i < n) : critical i y ≠ 0 := by
  intro e
  obtain ⟨H,rfl,u⟩ := LocalSize.hit e
  apply ((mem_closedBall.mp hy).trans_lt h).not_ge
  rw [dist_comm]
  exact (closest_spec c (n-1)).2 H ((Nat.le_of_dvd (Nat.succ_pos _) u).trans (by omega))
end Loss
end
end MandelbrotArea.Periods
