module

public import MandelbrotArea.SurgeryTurnVariation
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
# An unconditional uniform loss on single rotation frequencies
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

public lemma mod_power (h : x^q=1) (i : ℕ) : x^(i%q) = x^i := by
  have b := congrArg (fun n ↦ x^n) (Nat.mod_add_div i q)
  simpa only [pow_add,pow_mul,h,one_pow,mul_one] using b

/-- For single frequencies, the gap is uniform across all return periods.
The successive phase ratios have period one regardless of the frequency. -/
public theorem response_strict (s : InfiniteReturns c) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ {q : ℕ} {U V : Set ℂ} {t : ℂ},
      Level c q U V → IsPrimitiveRoot t q → ∀ k : ℕ,
      optimalCost c * ‖response c (t^k)‖ ≤ R := by
  obtain ⟨R,d,r,f⟩ := functional s (show 0 < 1 by decide)
  refine ⟨R,d,r,?_⟩
  intro q U V t v p k
  rcases (optimal_range c).1.eq_or_lt with e|e
  · rw [← e,zero_mul]; exact d.le
  obtain ⟨N,S,L,y,l,b⟩ := Sharp.attaining s e
  have z : ‖t^k‖ = 1 := by rw [norm_pow,p.norm'_eq_one v.pos.ne',one_pow]
  have x : (t^k)^q = 1 := by rw [pow_right_comm,p.pow_eq_one,one_pow]
  have a := f e b (fun i ↦ (t^k)^i) (fun i ↦ by rw [norm_pow,z,one_pow]) (geometric z)
  have j := value_periodic s (half_pos e) y.base l v p (fun i ↦ (t^k)^i)
  simp_rw [mod_power x] at j
  have w : L (fun i ↦ (t^k)^i) = response c (t^k) := by
    rw [j,← Spectrum.value p v.pos c k]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm ..
  rwa [w] at a
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
