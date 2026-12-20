module

public import MandelbrotArea.SurgeryRootFloorShiftResponse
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
# A bounded response forces cancellation
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

/-- A bounded collection of possible responses forces the total
complex mass to vanish by telescoping in both directions. -/
public theorem Response.cancel (H : Response U G C)
    (d : ∀ t, W t = 2*U t*W (t+1)) (r : Summable W) : HasSum W 0 := by
  choose V a using H.full
  let A := fun t ↦ W t * V t
  have m : Summable A := by
    refine Summable.of_norm_bounded (r.norm.mul_right C) fun t ↦ ?_
    unfold A
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (H.bound _ _ (a t)) (norm_nonneg _)
  let g := Equiv.addRight (1:ℤ)
  have P : (fun t ↦ (A ∘ g) t - A t) = W ∘ g := by
    funext t
    have l := H.equal d r (a (t+1)) (H.forward _ _ (a t))
    change W (t+1)*V (t+1)-W t*V t = W (t+1)
    rw [l,d t]
    ring
  have p := (g.hasSum_iff.mpr m.hasSum).sub m.hasSum
  rw [P,sub_self] at p
  exact g.hasSum_iff.mp p

public theorem Past.no_response (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) (w : Response (path c x Z) G C) : False :=
  H.nonzero s h (w.cancel (H.coeff_step s h) (H.coeff_sum s h)).tsum_eq

end
end MandelbrotArea.Periods.Surgery.RootFloor
