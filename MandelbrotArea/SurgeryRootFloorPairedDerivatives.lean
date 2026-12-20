module

public import MandelbrotArea.SurgeryRootFloorPairedSquare
import Mathlib.Analysis.Complex.Liouville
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
# Uniform bounds for all fixed orders of parameter response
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

/-- Under failure of coverage, every fixed order of response to
parameter changes is uniformly continuous on the scaled visits.
The inequality contains no parameter distances. -/
public theorem paired_derivatives (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (m : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ →
      (‖critical k c‖^2)^m *
        ‖iteratedDeriv m (critical (j+1)) c - iteratedDeriv m (critical (i+1)) c‖ ≤
        ε * ‖critical k c‖^2 * (weights c k)^m := by
  obtain ⟨A,u,H⟩ := paired_square s f b t
  have p := one_pos.trans_le u
  have v : 0 < (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  let η := ε/((m.factorial:ℝ)*A^m)
  obtain ⟨δ,d,F⟩ := H η (by unfold η;positivity)
  refine ⟨δ,d,?_⟩
  intro k i j h l z x y
  have K := norm_pos_iff.mpr (s.no_center k)
  have W := weights_pos c k
  let R := ‖critical k c‖^2/(A*weights c k)
  have r : 0 < R := by unfold R;positivity
  let g := fun a ↦ critical (j+1) a - critical (i+1) a
  have G : Differentiable ℂ g := (critical_entire _).fun_sub (critical_entire _)
  have Q := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m r
    (G.differentiableOn.diffContOnCl)
    (fun a Y ↦ F h l z x y _ (sphere_subset_closedBall Y))
  unfold g at Q
  rw [iteratedDeriv_fun_sub ((critical_entire _).analyticAt _).contDiffAt
    ((critical_entire _).analyticAt _).contDiffAt] at Q
  apply le_trans (mul_le_mul_of_nonneg_left Q (by positivity : 0 ≤ (‖critical k c‖^2)^m))
  apply le_of_eq
  unfold R η
  rw [div_pow,mul_pow]
  field_simp

end
end MandelbrotArea.Periods.Surgery.RootFloor
