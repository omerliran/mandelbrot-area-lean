module

public import MandelbrotArea.SurgeryRootFloorSlopingMinimum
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
# A time-weighted derivative estimate through half the orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

public lemma sloping_step (s : NoShort c n) (p : 0 < R)
    (h : ∀ j < (n+1)/2, R ≤ dist (critical j c) (critical n c))
    (y : i ≤ n) (m : (n+1)/2 ≤ i)
    (u : 2*dist (critical i c) (critical n c) ≤ R) :
    2*‖dyn c i‖ ≤ 9*‖dyn c n‖ := by
  rcases y.eq_or_lt with e|e
  · subst i
    linarith only [norm_nonneg (dyn c n)]
  have f := segment_bound s e p (fun j w ↦ h _ (by omega))
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  apply le_of_mul_le_mul_left _ p
  linarith only [f,mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c n))]

/-- A single time in the second half gives a derivative bound at
every earlier time in the first half, weighted by that time. -/
public lemma sloping_prefix (s : NoShort c n) (p : 0 < R)
    (h : ∀ j < (n+1)/2, R ≤ dist (critical j c) (critical n c))
    (y : i < (n+1)/2) :
    ((i:ℝ)+1)*R*‖dyn c i‖ ≤
      36*((n:ℝ)+1)*dist (critical i c) (critical n c)*‖dyn c n‖ := by
  obtain ⟨l,e,u,d,b⟩ := sloping_minimum c n p h
  have g := sloping_step s p h e u d
  let X := ((i:ℝ)+1)*R/((n:ℝ)+1)
  have N : (0:ℝ) < n+1 := by positivity
  have a : 0 < X := by unfold X; positivity
  have t : i < l := lt_of_lt_of_le y u
  have A (j : ℕ) (v : j < l-i) : X ≤ dist (critical j c) (critical l c) :=
    (div_le_iff₀' N).mpr (b i t j v)
  have f := segment_bound (s.weaken e) t a A (show (0:ℝ) < 1 by norm_num) le_rfl
  have z : 2*X ≤ R := by
    have Y : 2*((i:ℝ)+1) ≤ n+1 := by exact_mod_cast (show 2*(i+1) ≤ n+1 by omega)
    unfold X
    rw [← mul_div_assoc,div_le_iff₀ N]
    linarith only [mul_le_mul_of_nonneg_right Y p.le]
  have q : dist (critical i c) (critical l c) + X ≤ 2*dist (critical i c) (critical n c) := by
    linarith only [h _ y, d,z,dist_triangle_right (critical i c) (critical l c) (critical n c)]
  have r : X*‖dyn c i‖ ≤ 36*dist (critical i c) (critical n c)*‖dyn c n‖ := by
    linarith only [f,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c l)),
      mul_le_mul_of_nonneg_left g (dist_nonneg (x:=critical i c) (y:=critical n c))]
  unfold X at r
  rw [div_mul_eq_mul_div,div_le_iff₀ N] at r
  linarith only [r]

end
end MandelbrotArea.Periods.Surgery.RootFloor
