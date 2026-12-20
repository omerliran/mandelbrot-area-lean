module

public import MandelbrotArea.SurgeryRootFloorBeforePeak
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
# Finite counts near a strong visit from earlier visits alone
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

/-- A uniform lower derivative bound for the earlier neighbors of
one strong visit suffices to bound *all* its neighbors. -/
public theorem local_window (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η)
    (p : 0 < α) (d : 0 < δ) :
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {c : ℂ} {k j : ℕ}, InfiniteReturns c → Shielded c k B → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖Moment.point c k j‖ ≤ T →
      (∀ i ≤ j, ‖critical i c‖ ≤ (T+1)*‖critical k c‖ →
        dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
        α ≤ ‖dyn c (i+1)‖) →
      (visits c k k (Moment.point c k j) R).card ≤ N ∧
        ∀ i ∈ visits c k k (Moment.point c k j) R, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨A,a,H⟩ := source b
  have y := one_pos.trans_le t
  have Y := one_pos.trans_le a
  let θ := min α (η/(16*T*A))
  let R := min δ (min 1 (η/(128*T*A)))
  have X : 0 < θ := by unfold θ; positivity
  have u : 0 < R := by unfold R; positivity
  obtain ⟨N,G⟩ := Sweep.count b (show 1 ≤ T+1 by linarith only [t]) X
  refine ⟨R,θ,N,u,X,?_⟩
  intro c k j s w l F P V
  have Ω := H s w (norm_nonneg _)
  have Q := norm_pos_iff.mpr (s.no_center k)
  have L (i) (m : i ∈ visits c k k (Moment.point c k j) R) :
      i ≤ k ∧ ‖critical i c‖ ≤ (T+1)*‖critical k c‖ ∧ θ ≤ ‖dyn c (i+1)‖ := by
    obtain ⟨a,z⟩ := Moment.mem_visits.mp m
    have v := Moment.post_size m P
      (show R ≤ 1 from (min_le_right ..).trans (min_le_left ..))
    rw [Moment.point,norm_div,div_le_iff₀ Q] at v
    refine ⟨a,v,?_⟩
    rcases le_or_gt i j with h|h
    · apply (min_le_left ..).trans (V i h v ?_)
      rw [Moment.point,Moment.point,scale_dist] at z
      exact (div_le_iff₀ Q).mp (z.trans (min_le_left ..))
    exact (min_le_right ..).trans (Revisit.subsequent Ω t h a F P
      ((z.trans (min_le_right ..)).trans (min_le_right ..)))
  exact ⟨G s w L,fun i m ↦ (L i m).2.2⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
