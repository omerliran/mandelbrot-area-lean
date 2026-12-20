module

public import MandelbrotArea.SurgeryRootFloorSeparation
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
# Divergence of the reciprocal mass and long initial blocks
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

public theorem divergent (s : InfiniteReturns c) :
    Tendsto (weights c) atTop atTop := by
  obtain ⟨A,u,H⟩ := frequent_low
  have a := one_pos.trans_le u
  have F : ∀ m : ℕ, ∃ n, (m:ℝ) ≤ A*weights c n := by
    intro m
    induction m with
    | zero =>
      exact ⟨0,by rw [Nat.cast_zero,weights_zero,mul_one]; exact a.le⟩
    | succ m ih =>
      obtain ⟨k,h⟩ := ih
      obtain ⟨n,l,p⟩ := frequently_atTop.mp (H _ s) (k+1)
      have V : ‖dyn c n‖ ≤ A := by simpa only [show dyn c 0 = 1 from rfl,norm_one,mul_one] using p 0 (Nat.zero_le _)
      have t : 1 ≤ A*‖dyn c n‖⁻¹ := by
        rw [← div_eq_mul_inv,one_le_div (norm_pos_iff.mpr (s.nonzero _))]
        exact V
      have v := weights_mono c (show k ≤ n-1 by omega)
      refine ⟨n,?_⟩
      have G : weights c n = weights c (n-1)+‖dyn c n‖⁻¹ := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using weights_step c (n-1)
      rw [Nat.cast_succ,G]
      linarith only [h,t,mul_le_mul_of_nonneg_left v a.le]
  apply (weights_mono c).tendsto_atTop_atTop
  intro b
  obtain ⟨m,l⟩ := exists_nat_gt (A*b)
  obtain ⟨n,g⟩ := F m
  exact ⟨n,le_of_mul_le_mul_left (l.le.trans g) a⟩

/-- For arbitrarily large prescribed mass, a sufficiently small
visit must come after an initial block with that much mass. -/
public theorem long_sample (s : InfiniteReturns c) (L : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ}, ‖critical n c‖ ≤ r →
      ∃ m ≤ n, L ≤ weights c m ∧ Sample c m r := by
  obtain ⟨A,u,F⟩ : ∃ A : ℝ, Sampling A := sample
  obtain ⟨i,I⟩ := ((divergent s).eventually (eventually_ge_atTop L)).exists
  have a := one_pos.trans_le (Rescaling.Span.scale_one.trans u)
  obtain ⟨z,_,Z,H⟩ := Rescaling.least_zero (gap_clear c i)
    (proximity_pos s.exceptional_mem.2 i)
  let r := √(dist z c/(2*A))
  have v : 0 < r := by unfold r;positivity
  refine ⟨r,v,?_⟩
  intro n h
  obtain ⟨m,l,G,y,Y,Q⟩ := F s.exceptional_mem.2 v h
  refine ⟨m,l,I.trans (weights_mono c ?_),G⟩
  by_contra! J
  have M := (H y ⟨m,J.le,Y⟩).trans Q
  rw [show r^2 = dist z c/(2*A) from Real.sq_sqrt (by positivity),
    ← mul_div_assoc,le_div_iff₀ (by positivity)] at M
  linarith only [M,mul_pos a Z]

end
end MandelbrotArea.Periods.Surgery.RootFloor
