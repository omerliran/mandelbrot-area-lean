module

public import MandelbrotArea.SurgeryRootFloorPolynomial
public import MandelbrotArea.RimReturnGapRingStep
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
# A lift through a univalent branch from any point at the given distance
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

public lemma branch_size (h : Rescaling.Branch c n q B d)
    (a : dist w c = d) :
    ‖(quad c)^[q] w‖ ≤ 3*d*‖dyn c q‖ := by
  have e := estimate h (x:=w) (by
    linarith only [a,h.positive,mul_le_mul_of_nonneg_right h.large h.positive.le])
  rw [a] at e
  linarith only [e,h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
    norm_nonneg (critical q c)]

public theorem branch_lift (h : Rescaling.Branch c n q (128*K) d) (s : NoShort c n)
    (a : dist w c = d) (t : 1 ≤ K)
    (u : ‖(quad c)^[q] w‖ ≤ K*‖z‖) (v : ‖z‖ ≤ K*‖(quad c)^[q] w‖) :
    ∃ x, (quad c)^[q] x = z ∧ d ≤ 128*K*dist x c ∧ dist x c ≤ 128*K*d := by
  have p := h.positive
  have k := one_pos.trans_le t
  have D := norm_pos_iff.mpr (s.weaken h.short.le).nonzero
  have L : ‖critical q c‖ ≤ d*‖dyn c q‖ := by
    linarith only [h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
      norm_nonneg (critical q c)]
  have U : z ∈ ball ((quad c)^[q] c) ((128*K*d)*‖deriv ((quad c)^[q]) c‖/4) := by
    rw [mem_ball,(state c c q).2.deriv,← critical_eq]
    change _ < 128*K*d*‖dyn c q‖/4
    linarith only [dist_le_norm_add_norm z (critical q c),L,v,
      mul_le_mul_of_nonneg_left (branch_size h a) k.le,
      mul_le_mul_of_nonneg_right t (mul_pos p D).le,mul_pos p D]
  obtain ⟨x,e,rfl⟩ := koebe_quarter' ((iterate_entire c q).mono (subset_univ _)) h.univalent U
  refine ⟨x,rfl,le_of_not_gt fun w ↦ ?_,(mem_ball.mp e).le⟩
  have V := estimate h (x:=x) (by
    linarith only [w,mul_le_mul_of_nonneg_right h.large (dist_nonneg (x:=x) (y:=c)),
      mul_le_mul_of_nonneg_right h.large p.le,p])
  linarith only [mul_le_mul_of_nonneg_left V k.le,mul_lt_mul_of_pos_right w D,
    h.offset,h.outside a,u,mul_pos p D]

end
end MandelbrotArea.Periods.Surgery.RootFloor
