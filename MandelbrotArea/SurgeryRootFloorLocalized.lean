module

public import MandelbrotArea.SurgeryRootFloorFirstNear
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
# Large partial sums after a nearby precritical point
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

/-- A signed peak occurs after a precritical point has entered the
scale set by the parameter change times the absolute mass. The
parameter a need not be a nearest center. -/
public theorem localized (b : 1 ≤ B) (v : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ {c a : ℂ} {k n : ℕ}, InfiniteReturns c → Shielded c k B →
      n ≤ k → critical n a = 0 → weights c k*dist c a ≤ L*‖critical k c‖^2 →
      ∃ i ≤ n, ε*weights c k < ‖partialSum c (i+1)‖ ∧
        ∃ z ∈ zeros c i, dist z c ≤ C*weights c k*dist c a := by
  obtain ⟨A,r,U⟩ := source b
  obtain ⟨ε,C,p,t,H⟩ := late_peak (mul_pos v (one_pos.trans_le r))
  obtain ⟨J,g,V⟩ := center_weight
  let M := max C J
  have Y : 1 ≤ M := t.trans (le_max_left ..)
  refine ⟨ε,LastDisk.width*M,p,one_le_mul_of_one_le_of_one_le width_one Y,?_⟩
  intro c a k n s Z l e w
  have Ω := U s Z (norm_nonneg _)
  have q : 0 < dist c a := dist_pos.mpr (fun h ↦ s.no_center n (h.symm ▸ e))
  obtain ⟨x,X,D⟩ := V s.exceptional_mem.2 e
  have E : dist x c ≤ M*weights c k*dist c a := by
    apply D.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right ..) (weights_mono c l) (weights_pos _ _).le
        (zero_le_one.trans Y)) q.le
  obtain ⟨m,h,z,P,R,y,Q,G⟩ := first_near q Y (n:=n) (k:=k) ⟨x,X,E⟩
  have F : weights c k*dist c a ≤ L*A*(‖critical k c‖^2/A) := by
    rw [mul_assoc,mul_div_cancel₀ _ (one_pos.trans_le r).ne']
    exact w
  obtain ⟨i,I,W,N⟩ := H Ω h l e F Q
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C ≤ M from le_max_left ..)
      (weights_pos _ _).le) q.le).trans_eq G.symm)
  exact ⟨i,W,N,z,⟨m,I,P⟩,R⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
