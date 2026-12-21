module

public import MandelbrotArea.SurgeryNoAtomUniform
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
# Fixed-length windows have asymptotically unchanged total mass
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


/-- In particular even the largest summand has a vanishing share. -/
public theorem single (s : InfiniteReturns c) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≤ n, ‖dyn c i‖⁻¹ ≤ ε * Renorm.weights c n := by
  obtain ⟨R,u,W⟩ := uniform s p
  filter_upwards [W] with n H i l
  simpa using H (critical i c) {i} (by simpa using And.intro l u.le)

/-- The product of the least derivative so far and the total
reciprocal mass grows without bound. -/
public theorem product (s : InfiniteReturns c) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ i ≤ n, A < ‖dyn c i‖ * Renorm.weights c n := by
  filter_upwards [single s (inv_pos.mpr (by positivity : 0 < |A|+1))] with n h i l
  have e := h i l
  rw [inv_eq_one_div,inv_mul_eq_div,div_le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))
    (by positivity),one_mul,mul_comm] at e
  exact ((le_abs_self A).trans_lt (lt_add_one _)).trans_le e

public theorem ratio (s : InfiniteReturns c) :
    Tendsto (fun n ↦ Renorm.weights c (n+1)/Renorm.weights c n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l p
    filter_upwards with n
    exact p.trans_le ((one_le_div (Renorm.weights_pos c n)).mpr
      (Renorm.weights_mono c (Nat.le_succ _)))
  intro r p
  have y : 0 < r := one_pos.trans p
  have q : 0 < (r-1)/r := div_pos (sub_pos.mpr p) y
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (single s (half_pos q))] with n h
  have e := (h (n+1) le_rfl).trans_lt (mul_lt_mul_of_pos_right (half_lt_self q)
    (Renorm.weights_pos _ _))
  rw [div_mul_eq_mul_div,lt_div_iff₀ y] at e
  rw [div_lt_iff₀ (Renorm.weights_pos _ _)]
  linarith only [e,congrArg (fun z ↦ r*z) (Renorm.weights_step c n),
    Renorm.weights_pos c (n+1)]

/-- The limiting ratio is one for every fixed block length. -/
public theorem growth (s : InfiniteReturns c) (m : ℕ) :
    Tendsto (fun n ↦ Renorm.weights c (n+m)/Renorm.weights c n) atTop (𝓝 1) := by
  induction m with
  | zero =>
    simp [div_self (Renorm.weights_pos c _).ne']
  | succ m ih =>
    have G := ((ratio s).comp (tendsto_add_atTop_nat m)).mul ih
    rw [one_mul] at G
    refine G.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [comp_apply, Nat.add_succ]
    exact div_mul_div_cancel₀ (Renorm.weights_pos c _).ne'
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
