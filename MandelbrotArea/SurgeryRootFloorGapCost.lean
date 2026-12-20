module

public import MandelbrotArea.SurgeryRootFloorBranchWindow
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
# The mass of an orbit following a derivative peak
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

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
open scoped Real

/-- The threshold for the final derivative pays for the whole
remaining reciprocal mass, independently of the elapsed time. -/
public theorem gap_cost (e : 0 < ε) :
    ∃ K T : ℝ, 1 ≤ K ∧ 64*(K+1) ≤ T ∧ ∀ {c : ℂ} {h m n : ℕ}, InfiniteReturns c →
      m+1+n = h → T < ‖dyn c (m+1)‖ →
      GapAt c n (K^2) (dist ((quad c)^[m+1] c) c) →
      weights c h-weights c m ≤ ε*weights c h := by
  obtain ⟨K,A,g,t,H⟩ := annular_total
  refine ⟨K,max (64*(K+1)) (A/ε),g,le_max_left ..,?_⟩
  intro c h m n s u Y G
  have p : 0 < dist ((quad c)^[m+1] c) c := by
    rw [LastDisk.offset,← critical_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (s.no_center _))
  have F := H s.exceptional_mem.2 (G.weaken p (le_self_pow₀ g (by norm_num : (2:ℕ) ≠ 0)))
  have d := norm_pos_iff.mpr (s.nonzero (m+1))
  have X : A ≤ ε*‖dyn c (m+1)‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ e).mp ((le_max_right ..).trans Y.le)
  have o : total c ((quad c)^[m+1] c) n ≤ ε*weights c h*‖dyn c (m+1)‖ := by
    have P := F.trans (mul_le_mul X (weights_mono c (by omega : n ≤ h))
      (weights_pos _ _).le (by positivity))
    linarith only [P]
  nth_rw 1 [weights_parts c u]
  rw [add_sub_cancel_left,inv_mul_eq_div,div_le_iff₀ d]
  exact o

end
end MandelbrotArea.Periods.Surgery.RootFloor
