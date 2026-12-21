module

public import MandelbrotArea.SurgeryFourierMoment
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
# Endpoint control for the weighted orbit positions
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def position (c t : ℂ) (F : Finset (ℕ × ℕ)) :=
  ∑ l ∈ F, tilt c l * (moment c t l.2 - moment c t l.1)

public lemma position_mask (c t : ℂ) (h : Separate (n+1) F) :
    position c t F =
    ∑ i ∈ Finset.range (n+1), t^i * (mask c F i * (dyn c i)⁻¹ * critical i c) := by
  simp only [position,mask,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (n+1))]
  refine Finset.sum_congr rfl fun l v ↦ ?_
  have p := h.bounds l v
  rw [moment,moment,← truncate l p.1.le p.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split <;> ring

public theorem position_bound (s : InfiniteReturns c) (b : ‖t‖ = 1) (F : Finset (ℕ × ℕ)) :
    ‖(2-t)*position c t F - 2*c*sample c t F‖ ≤ 2*∑ l ∈ F, ends c l := by
  rw [position,sample,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have a :
      (2-t)*(tilt c l*(moment c t l.2-moment c t l.1)) -
        2*c*(tilt c l*(twisted c t l.2-twisted c t l.1)) =
        tilt c l * (edge c t l.1 - edge c t l.2) := by
    linear_combination tilt c l * telescope s t l.2 - tilt c l * telescope s t l.1
  rw [a,norm_mul,ends,mul_add]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (direction_norm _))
  exact (norm_sub_le _ _).trans (add_le_add (edge_bound s b _) (edge_bound s b _))
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
