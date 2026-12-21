module

public import MandelbrotArea.SurgeryTurnIdentity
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
# Unconditional strict cancellation and an estimate for every invariant functional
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

/-- Strict loss for any sequence whose successive phase ratios are periodic.
There is no bound on how many times the phase itself winds. -/
public theorem functional (s : InfiniteReturns c) (g : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ {L : Dual} {δ : ℝ}, 0 < δ → Invariant c δ L →
      ∀ a, (∀ i, ‖a i‖=1) → Pattern q (increment a) → δ*‖L a‖ ≤ R := by
  obtain ⟨r,e,p,h⟩ := improves s g
  refine ⟨(2-r)/2,by linarith only [p],by linarith only [e],?_⟩
  intro L δ d v a b w
  have l : Limited a := ⟨1,zero_le_one,fun i ↦ (b i).le⟩
  have u := v.dominated (a:=a+Obstruction.transfer c a) (show 0 ≤ 2-r by linarith only [p])
    (h.mono fun _ m ↦ m a b w)
  rw [map_add,v.fixed l,← two_mul,norm_mul,Complex.norm_two,le_div_iff₀ d] at u
  linarith only [u]

public theorem strict (s : InfiniteReturns c) : optimalCost c < 1 := by
  rcases (optimal_range c).1.eq_or_lt with e|e
  · rw [← e]; exact zero_lt_one
  obtain ⟨_,_,L,_,_,v⟩ := Sharp.attaining s e
  obtain ⟨R,_,r,u⟩ := functional s (show 0 < 1 by decide)
  have t := u e v 1 (fun _ ↦ norm_one) (step_pattern ⟨fun _ ↦ norm_one,fun _ _ ↦ rfl⟩)
  rw [v.one,norm_one,mul_one] at t
  exact t.trans_lt r
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
