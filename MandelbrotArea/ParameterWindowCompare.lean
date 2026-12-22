module

public import MandelbrotArea.ParameterWindowAlmost
public import MandelbrotArea.CenterGains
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
# The controlled disks also bound distance to the nearest center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}

public lemma decreasing (p : 0 < δ) (h : ∀ i, a i ∈ Icc (0:ℝ) (1/2)) :
    Antitone (radius δ a) := by
  apply antitone_nat_of_succ_le
  intro n
  have l := (radius_bounds p h n).1
  rw [show radius δ a (n+1)=radius δ a n*(1-a n) by
    rw [radius,radius,Finset.prod_range_succ,mul_assoc]]
  exact mul_le_of_le_one_right l.le (sub_le_self _ (h _).1)

public lemma safe (p : 0 < δ) (h : ∀ i, a i ∈ Icc (0:ℝ) (1/2))
    (v : ∀ n, ∀ w ∈ closedBall c (radius δ a n), ‖critical n w‖ ≤ 3) (n : ℕ) :
    radius δ a n ≤ size n c :=
  includes fun i t x q ↦ v i x (closedBall_subset_closedBall (decreasing p h t)
    (ball_subset_closedBall q))

public theorem controlled :
    ∀ᵐ c : ℂ ∂volume, c ∈ M →
      ∃ δ : ℝ, ∃ a : ℕ → ℝ, 0 < δ ∧ (∀ i, a i ∈ Icc (0:ℝ) (1/2)) ∧
        Summable (fun i ↦ a i^3) ∧
        ∀ᶠ n : ℕ in atTop, radius δ a n ≤ 9*((n:ℝ)+1)^2*proximity c (n-1) := by
  filter_upwards [polynomial,controlled_ae] with c t h w
  obtain ⟨δ,a,p,e,s,r⟩ := h w
  refine ⟨δ,a,p,e,s,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with n k v
  have b := (closest_spec c (n-1)).1
  exact (safe p e r n).trans (k _ (b.trans (by omega)))
end Window
end
end MandelbrotArea.Periods
