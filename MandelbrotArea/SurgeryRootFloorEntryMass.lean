module

public import MandelbrotArea.SurgeryRootFloorMarkedPeak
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
# Reciprocal mass bounded by the growth since an actual return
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

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open RigidReturn
open FlightPressure.Chart.Plane (scale_dist)
open Moment (visits)

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator

/-- Only data at actual orbit visits remain in this estimate.
The input h can be as late as the first entry to the larger disk. -/
public theorem entry_mass (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A : ℝ, T ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h ≤ k → (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹)*weights c h ≤ 32068*weights c k := by
  obtain ⟨C,y,H⟩ := sample
  have v := one_pos.trans_le t
  have Y : 1 ≤ C*(1002*T)^2 :=
    one_le_mul_of_one_le_of_one_le (Rescaling.Span.scale_one.trans y)
      (one_le_pow₀ (by linarith only [t]))
  obtain ⟨A,_,G⟩ := delay_mass b Y (by norm_num : (0:ℝ) < 1/2)
  refine ⟨max T A,le_max_left ..,?_⟩
  intro c k h s w l U I e
  have P := norm_pos_iff.mpr (s.no_center k)
  let r := 1002*T*‖critical k c‖
  have f : 1002*‖critical k c‖ ≤ r := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right t P.le]
  obtain ⟨m,M,Q,x,X,d⟩ := H s.exceptional_mem.2 (show 0 < r by unfold r;positivity)
    (by linarith only [f,P])
  have K := Q.complete s.exceptional_mem.2 f (I:=I) (by
    intro i V
    refine ⟨(e i V).1,?_⟩
    unfold r
    linarith only [(e i V).2])
  have F : weights c h ≤ 2*weights c m := by
    rcases le_or_gt h m with a|a
    · linarith only [weights_mono c a,weights_pos c m]
    have Z : dist x c ≤ C*(1002*T)^2*‖critical k c‖^2 := by
      unfold r at d
      exact d.trans_eq (by rw [mul_pow,mul_assoc])
    have V := G s w a l (fun j J ↦ (mul_le_mul_of_nonneg_right
      (le_max_right T A) P.le).trans_lt (U j J)) ⟨x,⟨m,le_rfl,X⟩,Z⟩
    linarith only [V]
  have p : 0 ≤ ∑ i ∈ I, ‖dyn c (i+1)‖⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith only [K,mul_le_mul_of_nonneg_left F p]

end
end MandelbrotArea.Periods.Surgery.RootFloor
