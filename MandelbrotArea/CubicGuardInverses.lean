module

public import MandelbrotArea.CubicGuardBand
public import MandelbrotArea.RimReturnPlaneCouplingInverse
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

/-!
# One large parameter derivative gives simultaneous inverse disks
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Surgery.FlightPressure.Chart.Plane.Punctured.Moment
open Punctures.Contacts
variable {T θ ω : ℝ}

open Exchange.Duration.Ordered.Flatness.Mass.Clear.Response.Intervals.Allowance.Coupling
  (branches)

/-- At one moving visit, all preceding visits in a bounded disk have
inverse branches on the same relative scale. -/
public theorem inverses (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (k₀ : 1 ≤ K) (a₀ : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k n : ℕ}, ‖critical k c‖ < ε → Gap.Shielded c k B →
      High.energy c k (N+1) ≤ K → n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
      η ≤ proximity c n * ‖rate c n‖ →
      ∀ j ≤ n, ‖critical j c‖ ≤ T*‖critical k c‖ →
        (∀ i < j, ε*‖critical k c‖ < dist (critical j c) (critical i c)) ∧
        ∀ l ≤ j, Backward.Inverse c (critical j c) (critical (j-l) c) l
          (ε*‖critical k c‖) := by
  obtain ⟨r,q,H⟩ := quiet s f b (show 1 ≤ T+1 by linarith) N k₀ a₀
  have y := lt_min q one_pos
  refine ⟨_,y,?_⟩
  intro k n A S D m X L j w Y
  have g := norm_pos_iff.mpr (s.no_center k)
  have p : T*‖critical k c‖ ≤ (T+1)*‖critical k c‖ := by linarith only [g]
  have W (i : ℕ) (e : i < j) : min r 1 * ‖critical k c‖ <
      dist (critical j c) (critical i c) := by
    by_contra! z
    apply L.not_gt
    refine H (A.trans_le (min_le_left ..)) S D e w m ?_ (X.trans p)
      (z.trans (mul_le_mul_of_nonneg_right (min_le_left ..) g.le))
    have a := z.trans (mul_le_mul_of_nonneg_right (min_le_right ..) g.le)
    rw [dist_eq_norm'] at a
    linarith only [a,Y,norm_sub_norm_le (critical i c) (critical j c)]
  exact ⟨W,fun l ↦ branches (mul_pos y g)
    (fun i h ↦ (W i h).le.trans_eq (dist_comm ..))⟩
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
