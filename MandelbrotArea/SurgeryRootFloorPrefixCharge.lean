module

public import MandelbrotArea.SurgeryRootFloorFractionCoverage
public import MandelbrotArea.SurgeryRootFloorWindowExpansion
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
# A forward orbit test using only the initial fraction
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

variable {b t : ℕ}

public lemma prefix_charge (s : c ∉ attracting) (e : (quad c)^[j] z = 0)
    (u : j < t) (l : dist z c ≤ R) :
    1 ≤ R*expansion c 0 t := by
  have a := dist_nonneg.trans l
  have h : dist ((quad c)^[0] z) (critical 0 c) ≤ R*‖dyn c 0‖ := by
    simpa only [id_eq,iterate_zero_apply,critical,dyn,mulAt,orbit,norm_one,mul_one] using l
  apply (cost_to_root s (Nat.zero_le _) e a h).trans
  apply mul_le_mul_of_nonneg_left _ a
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right u)
    fun _ _ _ ↦ by positivity

/-- Only ordinary forward critical values and dynamical derivatives
in the first t steps and at the end occur in this test. -/
public theorem early_charge (b : ℕ) (k : 1 ≤ K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → ‖dyn c (n+1)‖ ≤ K →
      C*‖critical n c‖^2*expansion c 0 t < 1 →
      ∃ H : ↑components, t < period H ∧ period H ≤ n+1 ∧ score c H ≤ D := by
  obtain ⟨C,D,p,q,h⟩ := fraction b k
  refine ⟨C,D,p,q,?_⟩
  intro c n t s l y w
  exact h s l y fun j u z Z ↦ lt_of_not_ge fun d ↦ w.not_ge (prefix_charge s Z u d)

public theorem charge_growth (b : ℕ) (p : 0 < b) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K →
        1 ≤ C*‖critical n c‖^2*expansion c 0 (n/b+1) := by
  obtain ⟨C,u,G⟩ := fraction_failure b k
  refine ⟨C,u,?_⟩
  intro c s f
  filter_upwards [G s f] with n g e
  obtain ⟨j,h,z,a,m⟩ := g e _ (Nat.lt_mul_div_succ n p)
  exact prefix_charge s a h m

end
end MandelbrotArea.Periods.Surgery.RootFloor
