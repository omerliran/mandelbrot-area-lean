module

public import MandelbrotArea.SurgeryAttachmentPotential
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
# A vanishing second moment for the boundary responses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Attachment

open RadialSum RadialSum.TracePair.Chebyshev

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


public theorem small (s : InfiniteReturns c) (d : 0 < δ) (a : carry c δ) (e : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      (∑ k ∈ Finset.range q, ‖response c (t^k)‖^2) ≤ q * ε := by
  have h : 0 < ε * δ^2 / 4 := by positivity
  obtain ⟨L,l,g⟩ := Phase.average s h
  refine ⟨L,l,?_⟩
  intro q j U V v t b
  obtain ⟨n,u,f,G⟩ := (Frequently.and_eventually a
    (g.and (comparison s v b h))).exists
  have H := f q j t b
  have J := Finset.sum_le_sum G
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at J
  have o := weights_pos c n
  apply le_of_mul_le_mul_right _ (show 0 < (δ * Renorm.weights c n)^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u.le 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (J.trans ?_)
  linarith
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
