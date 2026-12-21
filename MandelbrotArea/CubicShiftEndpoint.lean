module

public import MandelbrotArea.CubicShiftUnits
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
# Both rates in units of the nearer endpoint
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}

/-- A bound on the visit count through the second time controls
both rates in the second time's own parameter units. -/
public theorem endpoint (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (N : ℕ) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < d → Shielded c k B →
      i < j → j ≤ k → ‖x‖ ≤ T → (Moment.visits c k j x R).card ≤ N →
      dist (Moment.point c k i) x ≤ d → dist (Moment.point c k j) x ≤ d →
      cost c j i < ε ∧ cost c j j < ε := by
  obtain ⟨α,a,g,F⟩ := Gap.RigidReturn.Extension.base b
  have w := one_pos.trans_le t
  have A : 1 ≤ T+1 := by linarith
  obtain ⟨r,q,H⟩ := bounded_count s f
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ A (n:=2)) b)
    ((one_le_div a).mpr (g.trans t)) (div_pos p (one_pos.trans_le A)) N u
  let d := min 1 (min (r*α) (r/(T+1)))
  have h : 0 < d := by unfold d; positivity
  have D : d ≤ r*α := (min_le_right ..).trans (min_le_left ..)
  refine ⟨d,h,?_⟩
  intro k i j x z S l m y W X Y
  have C := post_size (mem_visits.mpr ⟨le_refl j,Y⟩) y (show d ≤ 1 from min_le_left ..)
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at C
  have v := C.trans_lt ((lt_div_iff₀' (one_pos.trans_le A)).mp
    (z.trans_le ((min_le_right ..).trans (min_le_right ..))))
  obtain ⟨P,Q⟩ := factor (r:=r) s a ((F s.exceptional_mem.2 S).earlier j m) y
  exact H v (Shield.prefix_bounds S m A C 1).1 l le_rfl P
    ((Finset.card_le_card (rescale_count s (one_pos.trans_le A) C)).trans W)
    (Q (X.trans D)) (Q (Y.trans D))
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
