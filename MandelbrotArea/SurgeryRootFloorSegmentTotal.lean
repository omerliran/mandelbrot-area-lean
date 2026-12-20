module

public import MandelbrotArea.SurgeryRootFloorSegmentPacking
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
# Derivative mass in a protected block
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

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}


public theorem segment_total (e : 0 < ε) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c y : ℂ} {n t : ℕ} {r R : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → 2000000000*R ≤ r →
      Segments c y t n r → ¬ WideFlat.Return c y (t+1) r ε →
      dist (critical n c) y ≤ R →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨N,v⟩ := segment_packing e
  refine ⟨8+16*N,le_add_of_nonneg_right (by positivity),?_⟩
  intro c y n t r R I s p L A f g q
  have X := no_short_of_out s n
  have G (i) (u : i ∈ I) : ‖dyn c i‖ ≤ 8*‖dyn c n‖ := by
    obtain ⟨a,b,d⟩ := q i u
    exact A.slope s p (by linarith only [p,L,g]) a b (by linarith only [p,L,d])
  have W := sum_from_bands (fun i ↦ ‖dyn c i‖) N
    (fun i a ↦ Backward.regular X _ (q _ a).1) ?_ (by positivity) G
  · linarith only [W,norm_nonneg (dyn c n)]
  intro J D z d H
  apply v p d A f
  · intro i a
    linarith only [L,g,(q i (z a)).2.2,dist_triangle (critical i c) (critical n c) y]
  · intro i a
    obtain ⟨x,w⟩ := H i a
    exact ⟨x,by linarith only [w,d]⟩
  exact fun i a ↦ ⟨(q i (z a)).1,(q i (z a)).2.1⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
