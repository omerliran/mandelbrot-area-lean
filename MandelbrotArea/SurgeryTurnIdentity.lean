module

public import MandelbrotArea.SurgeryTurnPhase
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive weighted loss yields uniform cancellation at the given period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

open Obstruction

public theorem identity (c : ℂ) (h : ∀ i, ‖a i‖=1) (n : ℕ) :
    costSum c (a + Obstruction.transfer c a) n + spent c (increment a) n =
    costSum c a n + costSum c (Obstruction.transfer c a) n := by
  induction n with
  | zero => simp [spent,costSum,Obstruction.transfer]
  | succ n y =>
    have b := congrArg (fun r : ℝ ↦ r * ‖dyn c (n+1)‖⁻¹)
      (triangle_gap (h n) (h (n+1)) (critical n c))
    rw [costSum,Finset.sum_range_succ,spent,Finset.sum_range_succ (charge c (increment a)),
      costSum,Finset.sum_range_succ _ (n+1),costSum,Finset.sum_range_succ _ (n+1)]
    rw [costSum,spent,costSum,costSum] at y
    simp only [Pi.add_apply] at y ⊢
    rw [charge,increment]
    simp only [Obstruction.transfer] at y ⊢
    linarith only [y,b]

public theorem improves (s : InfiniteReturns c) (g : 0 < q) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ n in atTop, ∀ a, (∀ i, ‖a i‖=1) →
      Pattern q (increment a) →
      costSum c (a + Obstruction.transfer c a) n ≤ (2-r)*Renorm.weights c n := by
  obtain ⟨r,e,d⟩ := density s g
  refine ⟨min r 1,lt_min e zero_lt_one,min_le_right _ _,?_⟩
  filter_upwards [d] with n h a b w
  have v : costSum c a n = Renorm.weights c n := by
    simp only [costSum,b,one_mul,Renorm.weights]
  have t := mul_le_mul_of_nonneg_right (min_le_left r 1) (weights_pos c n).le
  linarith only [identity c b n,v,shift_cost s a n,h _ w,t]
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
