module

public import MandelbrotArea.SurgeryRootFloorDropReturn
public import MandelbrotArea.RimReturnExteriorCoverage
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
# Coverage from bounded terminal derivatives alone at large drops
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

/-- No derivative record, bound on earlier inverse derivatives,
or control of cancellation is needed. Every sufficiently large
spatial drop at bounded terminal derivative gives a component of
the specified period. -/
public theorem bounded_component (k : 1 ≤ K) :
    ∃ T D : ℝ, 2 ≤ T ∧ 0 < D ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K → y ∈ zeros c n →
      (∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨A,_,F⟩ := drop_return
  obtain ⟨L,D,l,d,H⟩ := ExteriorLift.exact_period k
  let T := max 2 (A*L^2*K^2)
  have b : 2 ≤ T := le_max_left ..
  refine ⟨T,D,b,d,?_⟩
  intro c y n s j u Y G
  have r : 1 ≤ L := by linarith only [l]
  have Q := (F s r k u Y (fun i m z Z ↦
    (mul_le_mul_of_nonneg_right (le_max_right 2 _) dist_nonneg).trans
      (G _ ⟨i,by omega,Z⟩))).2.2
  exact H s j u (Powers.weaker Q (le_mul_of_one_le_right
    (zero_le_one.trans r) (Real.one_le_sqrt.mpr k)))

public theorem bounded_coverage (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧
        ∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) → Ample c := by
  obtain ⟨T,D,b,d,H⟩ := bounded_component k
  refine ⟨T,b,?_⟩
  intro c s h
  apply VariableDisk.repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨u,y,Y,G⟩,j⟩
  exact H s j u Y G

public theorem bounded_drops (s : c ∉ attracting) (f : ¬Ample c) (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K →
      ∀ y ∈ zeros c n, ∃ z ∈ zeros c (n-1), dist z c < T*dist y c := by
  obtain ⟨T,b,G⟩ := bounded_coverage k
  refine ⟨T,b,?_⟩
  by_contra q
  apply f
  apply G s
  apply (not_eventually.mp q).mono
  intro n e
  push Not at e
  exact e

end
end MandelbrotArea.Periods.Surgery.RootFloor
