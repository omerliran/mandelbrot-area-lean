module

public import MandelbrotArea.SurgeryRootFloorEarlierVisits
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
# Coverage from sparse comparable visits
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

/-- A bounded count of earlier returns satisfying both comparisons
suffices. The omitted initial part can be any fixed length. -/
public theorem sparse_coverage (m : ℕ) (k : 1 ≤ K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} (t : ℕ), c ∉ attracting →
      (∃ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ K ∧
        ((Finset.Ico t n).filter fun i ↦
          ‖critical i c‖ ≤ T*‖critical n c‖ ∧
          ‖dyn c i‖ ≤ (27/4)^m*‖dyn c n‖).card < m) → Ample c := by
  obtain ⟨T,a,h⟩ := earlier_visits m k
  refine ⟨T,a,?_⟩
  intro c t s e
  by_contra f
  obtain ⟨n,⟨l,w⟩,g⟩ := (e.and_eventually (h s f t)).exists
  obtain ⟨I,u,v⟩ := g l
  apply w.not_ge
  apply u.ge.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨r,b,x,y⟩ := v i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨r,b⟩,x,y⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
