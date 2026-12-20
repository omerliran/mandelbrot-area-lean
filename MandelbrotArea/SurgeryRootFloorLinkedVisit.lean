module

public import MandelbrotArea.SurgeryRootFloorHalfDepth
public import MandelbrotArea.OrbitPowerRestart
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
# Choosing an earlier visit while controlling both derivatives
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

public lemma linked (s : c ∉ attracting) (p : 0 < n)
    (h : 1 ≤ L) (A₀ : ¬ Contacts.Deep c n L) :
    ∃ i < n, ‖critical i c‖ ≤ (L+2)*‖critical n c‖ ∧
      ‖dyn c i‖ ≤ (27/4)*‖dyn c n‖ ∧
      ‖dyn c (i+1)‖ ≤ ((27/4)*(L+2))*‖dyn c (n+1)‖ := by
  obtain ⟨i,v⟩ := Visits.nearest c n p
  have b := OrbitPower.nearest_derivative (no_short_of_out s _) v
  unfold Contacts.Deep at A₀
  push Not at A₀
  obtain ⟨j,t,g⟩ := A₀
  have r : ‖critical i c‖ ≤ (L+2)*‖critical n c‖ := by
    have d := v.2 j t
    rw [dist_eq_norm,dist_eq_norm] at d
    linarith only [d,g,norm_sub_le (critical j c) (critical n c),
      norm_le_norm_sub_add (critical i c) (critical n c)]
  refine ⟨i,v.1,r,b,?_⟩
  rw [Rescaling.critical_step,Rescaling.critical_step]
  linarith only [mul_le_mul r b (norm_nonneg _) (by positivity)]

/-- At a bounded terminal derivative one can either produce the
component now or step to a strictly earlier bounded return. -/
public theorem predecessor (k : 1 ≤ K) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K →
      (∃ H : ↑components, period H = n+1 ∧ score c H ≤ D) ∨
      ∃ i < n, ‖critical i c‖ ≤ T*‖critical n c‖ ∧
        ‖dyn c i‖ ≤ (27/4)*‖dyn c n‖ ∧ ‖dyn c (i+1)‖ ≤ (27/4)*T*K := by
  obtain ⟨L,D,l,d,H⟩ := ExteriorLift.exact_period k
  have t : 1 ≤ L := by linarith only [l]
  refine ⟨L+2,D,by linarith only [t],d,?_⟩
  intro c n s u g
  by_cases h : Contacts.Deep c n L
  · exact Or.inl (H s u g h)
  obtain ⟨i,a,e,r,q⟩ := linked s u t h
  exact Or.inr ⟨i,a,e,r,q.trans (mul_le_mul_of_nonneg_left g (by positivity))⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
