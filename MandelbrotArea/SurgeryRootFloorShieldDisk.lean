module

public import MandelbrotArea.SurgeryRootFloorUpperValue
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

/-!
# A dynamical radius for testing the parameter orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

/-- This disk depends only on the finite dynamical orbit. It lies
strictly inside the parameter disk without earlier centers. -/
public theorem shield_disk (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k : ℕ}, c ∉ attracting → Shielded c k B →
      ‖critical k c‖^2/(A*weights c k) ≤ (1/2)*proximity c k ∧
      ∀ a ∈ closedBall c (‖critical k c‖^2/(A*weights c k)), ∀ i ≤ k,
        ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical i a‖ ≤ 2*T*‖critical k c‖ := by
  obtain ⟨L,K,l,u,H⟩ := parameter_floor b
  have q := one_le_mul_of_one_le_of_one_le l t
  have a := one_le_mul_of_one_le_of_one_le u q
  refine ⟨K*(64*L*T),by linarith only [a,u],?_⟩
  intro c k s h
  have v := norm_pos_iff.mpr (LocalSize.no_zero s k)
  have w := one_pos.trans_le u
  have W := weights_pos c k
  let R := ‖critical k c‖^2/(K*weights c k)
  have p : 0 < R := by unfold R;positivity
  have e : ‖critical k c‖^2/(K*(64*L*T)*weights c k) = R/(64*L*T) := by
    unfold R
    rw [div_div]
    ring
  rw [e]
  constructor
  · have D : R < proximity c k := by
      by_contra! J
      let U := closest c k
      have i : period U-1 ≤ k := Nat.sub_le_iff_le_add.mpr (closest_spec c k).1
      have I : (central U).val ∈ closedBall c R := by
        rw [mem_closedBall,dist_comm]
        exact J
      have M := H s h _ I _ i
      rw [(central_hit U).hit,norm_zero] at M
      exact (div_pos v (one_pos.trans_le l)).not_ge M
    have Z := half_disk p l t
    linarith only [Z.1,Z.2,D,p]
  intro a Y i I V
  exact upper_value p v l t (fun z Z ↦ H s h z Z i I) V Y

end
end MandelbrotArea.Periods.Surgery.RootFloor
