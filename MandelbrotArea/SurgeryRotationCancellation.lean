module

public import MandelbrotArea.SurgeryRotationUpper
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
# A bounded sequence of signed traces forces cancellation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


public lemma prefixes (s : InfiniteReturns c) (e : 0 < ε)
    (h : ∀ᶠ n in atTop, ‖partialSum c (n+1)‖ ≤ ε * Renorm.weights c n) :
    ∀ᶠ n in atTop, ∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ ε * Renorm.weights c n := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  filter_upwards [(divergent s).eventually (eventually_ge_atTop (Renorm.weights c N / ε))]
    with n a i d
  rcases le_total N i with l|l
  · exact (g i l).trans (mul_le_mul_of_nonneg_left (weights_mono c d) e.le)
  rw [div_le_iff₀ e,mul_comm] at a
  exact (partialSum_le (Nat.succ_le_succ l)).trans a

/-- A bounded subsequence of signed traces forces uniform
cancellation at every earlier cutoff. -/
public theorem cancellation (s : InfiniteReturns c)
    (h : ∀ L : ℕ, ∃ q ≥ L, ∃ U V, Level c q U V ∧ realTrace c q ≤ R)
    (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ ε * Renorm.weights c n := by
  obtain ⟨L,_,g⟩ := upper s (show 0 < Real.exp (-(2*R))*ε^2 by positivity)
  obtain ⟨q,d,U,V,v,l⟩ := h L
  apply prefixes s e
  filter_upwards [g q d U V v] with n f
  have b : Real.exp (-(2*R)) ≤ Real.exp (-(2*realTrace c q)) :=
    Real.exp_le_exp.mpr (by linarith)
  have J := (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans f
  rw [mul_assoc,← mul_pow] at J
  have F := le_of_mul_le_mul_left J (Real.exp_pos _)
  have a := weights_pos c n
  exact le_of_sq_le_sq F (by positivity)
end Phase

end
end MandelbrotArea.Periods.Susceptibility
