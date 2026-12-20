module

public import MandelbrotArea.SurgeryRootFloorSeparateLift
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
# A gap at the shifted critical value from clustered roots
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


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
open scoped Real

/-- If all the earlier roots are close to one zero, an annulus
about the next critical value is free of roots of the remaining
depth. Only roots strictly before the last index enter the test. -/
public theorem cluster_gap (s : InfiniteReturns c) (p : 0 < R)
    (U : InjOn ((quad c)^[m]) (ball c (64*R)))
    (y₀ : (quad c)^[m] y = 0) (y₁ : dist y c ≤ R)
    (k₀ : 1 ≤ K) (f : 4*(K+1)*‖critical m c‖ < R*‖dyn c m‖)
    (u : m+1+n = h)
    (H : ∀ i < h, ∀ x, (quad c)^[i] x = 0 → dist x c ≤ R →
      16*K*dist x y < dist y c) :
    GapAt c n (K^2) (dist ((quad c)^[m+1] c) c) := by
  intro i l z Z
  obtain ⟨v,rfl⟩ := Ramified.root c z
  rw [LastDisk.offset,← critical_eq,show dist (quad c v) c = ‖v‖^2 from by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow],← mul_pow,← mul_pow]
  by_contra! G
  have C := zero_le_one.trans k₀
  obtain ⟨x,X,L,Y⟩ := separate_lift s p U y₀ y₁ k₀ f
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp G.1)
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp G.2)
  have W : (quad c)^[i+1+m] x = 0 := by
    rw [iterate_add_apply,X,iterate_succ_apply]
    exact Z
  exact Y.not_gt (H _ (by omega) _ W L)

public lemma weights_parts (c : ℂ) (u : m+1+n = h) :
    weights c h = weights c m + ‖dyn c (m+1)‖⁻¹ *
      total c ((quad c)^[m+1] c) n := by
  have Z (j) : total c c j = weights c j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(state c c i).2.deriv]
    rfl
  rw [← Z h,← Z m,parts c c u,(state c c m).2.deriv,← critical_eq,
    Rescaling.critical_step]
  rfl

end
end MandelbrotArea.Periods.Surgery.RootFloor
