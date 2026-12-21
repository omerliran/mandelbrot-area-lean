module

public import MandelbrotArea.SurgeryNoAtomImpossible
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
# No concentration of reciprocal derivative mass on moving disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


/-- There are no concentration points, including for a parameter on
the boundary of M. -/
public theorem every (s : InfiniteReturns c) (x : ℂ) : Light c x := by
  by_contra h
  obtain ⟨Z,H⟩ := heavy_past s h
  have V (i) : ¬Light c (path c x Z i) := by
    change path c x Z i ∈ {y | ¬Light c y}
    rw [H.locus s h]
    exact mem_range_self _
  refine impossible s.exceptional_mem.1 (H.inside s) H.path_step (H.injective s)
    (fun i ↦ heavy_visible s (V i)) (H.coeff_sum s h) (H.coeff_step s h) ?_
  have P (i) : path c x Z i ≠ 0 := by
    have L := heavy_regular s (V i) 1
    rw [show (1:ℕ) = 0+1 by rfl, mulAt_step] at L
    exact right_ne_zero_of_mul (left_ne_zero_of_mul L)
  intro i
  induction i using Int.induction_on with
  | zero => rw [coeff_zero]; exact one_ne_zero
  | succ i ih => exact right_ne_zero_of_mul ((H.coeff_step s h i) ▸ ih :
      2 * path c x Z i * coeff c x Z (i+1) ≠ 0)
  | pred i ih =>
    rw [H.coeff_step s h,sub_add_cancel]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (P _)) ih

/-- The center of the test disk may move with the cutoff. -/
public theorem uniform (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℂ, ∀ I : Finset ℕ,
      (∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε * Renorm.weights c n := by
  obtain ⟨F,_,v,g⟩ := moving_disks s p
  obtain ⟨R,u,w⟩ := g 1 one_pos
  refine ⟨R,u,?_⟩
  filter_upwards [w] with n t x
  exact t x fun y l ↦ (v y l (every s y)).elim
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
