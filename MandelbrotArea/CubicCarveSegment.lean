module

public import MandelbrotArea.CubicCarveScale
public import MandelbrotArea.OrbitPowerReturn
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
# Return detection on a consecutive pair
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


variable {θ : ℝ}

/-- Only the open interval between consecutive visits is required
to stay away from the critical value. -/
public theorem segment (d : Carve.Budget C) (s : Rate.Safe c (n+1) θ)
    (l : k < n+1) (q : 1 ≤ A) (t : 1 ≤ K)
    (h : dist (critical k c) c ≤ K * dist (critical (n+1) c) c)
    (a : ∀ j, k < j → j < n+1 →
      K * dist (critical (n+1) c) c ≤ dist (critical j c) c)
    (v : ‖dyn c (n+1)‖ ≤ A * ‖dyn c k‖) :
    ∃ j, j+1 ≤ n+1-k ∧ ‖critical j c‖ < 2048*A*K*‖critical n c‖ ∧
      ‖critical n c‖ * ‖dyn c j‖ ≤ 2*A*limit C ∧
      ‖dyn c (j+1)‖ < 8192*A^2*K*limit C := by
  rw [Gap.square_distance] at h a
  have p := norm_pos_iff.mpr s.avoids
  have y : n-(n-k) = k := Nat.sub_sub_self (by omega)
  have e : 2*‖critical n c‖ * ‖mulAt c (critical (n-(n-k)) c) (n-k)‖ ≤ A := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.weaken l.le).nonzero)
    rw [y,mul_assoc,← norm_mul]
    have B : mulAt c (critical k c) (n-k) * dyn c k = dyn c n := by
      rw [critical_eq]
      exact (NeutralCycle.weight_add c c (n-k) k).symm.trans
        (by rw [Nat.sub_add_cancel (by omega : k ≤ n)]; rfl)
    rw [B,← Rescaling.critical_step]
    exact v
  obtain ⟨j,u,b,w⟩ := scale (c:=c) d p q t rfl (Nat.sub_le n k)
    (fun j o ↦ a (n-j) (by omega) (by omega)) (by rw [y]; exact h) e
  refine ⟨j,by omega,b,w,?_⟩
  rw [Rescaling.critical_step]
  have f := norm_pos_iff.mpr (s.weaken (show j ≤ n+1 by omega)).nonzero
  have Q := zero_lt_one.trans_le q
  have T := zero_lt_one.trans_le t
  linarith only [mul_lt_mul_of_pos_right b f,
    mul_le_mul_of_nonneg_left w (show 0 ≤ A*K by positivity)]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
