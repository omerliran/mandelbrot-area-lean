module

public import MandelbrotArea.SurgeryFunctionalCompute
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
# Joint estimates at arbitrarily late common horizons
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
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public theorem sustain (s : InfiniteReturns c) (h : ¬Coherent c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ {a z}, Computes c a z → ∀ R : ℝ, 0 ≤ R → R < δ * ‖z‖ →
        ∀ᶠ k in tailFilter, R * Renorm.weights c (N k) < costSum c a (N k) := by
  obtain ⟨δ,e,N,S,L,w,g,_⟩ := realize s h
  refine ⟨δ,e,N,w.late,?_⟩
  intro a z u R p r
  obtain ⟨b,y⟩ := compute s e w g u
  have k : R/δ < ‖L a‖ := by rw [y,div_lt_iff₀ e,mul_comm]; exact r
  filter_upwards [(g a (admissible_of_limited c b)).norm.eventually (lt_mem_nhds k)] with n f
  exact lt_of_not_ge fun d ↦ f.not_ge (action_bound e w d p)

public theorem joint (s : InfiniteReturns c) (h : ¬Coherent c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {a z}, Computes c a z → ∀ R : ℝ, 0 ≤ R →
        (∀ᶠ n in atTop, costSum c a n ≤ R * Renorm.weights c n) → δ * ‖z‖ ≤ R := by
  obtain ⟨δ,e,N,S,L,w,g,v⟩ := realize s h
  refine ⟨δ,e,?_⟩
  intro a z u R p k
  have d := v.dominated p k
  rwa [(compute s e w g u).2,le_div_iff₀ e,mul_comm] at d

public theorem small_tests (s : InfiniteReturns c)
    (u : ∀ ε : ℝ, 0 < ε → ∃ a, Computes c a 1 ∧
      ∀ᶠ n in atTop, costSum c a n ≤ ε * Renorm.weights c n) : Coherent c := by
  by_contra g
  obtain ⟨δ,e,b⟩ := joint s g
  obtain ⟨a,w,k⟩ := u _ (half_pos e)
  have d := b w _ (half_pos e).le k
  rw [norm_one,mul_one] at d
  exact (half_lt_self e).not_ge d
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
