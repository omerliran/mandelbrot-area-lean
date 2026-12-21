module

public import MandelbrotArea.SurgerySparseDisjoint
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
# Uniform decay on sparse time sets and on every long-period residue class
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


/-- A set of times with sufficiently large gaps has arbitrarily small
weight, uniformly over all such sets at each late cutoff. -/
public theorem sparse (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ L > 0, ∀ᶠ n in atTop, ∀ I : Finset ℕ, apart I L → (∀ i ∈ I, i ≤ n) →
      ∑ i ∈ I, ‖dyn c i‖⁻¹ ≤ ε * Renorm.weights c n := by
  have e : 0 < 4/ε := by positivity
  obtain ⟨m,U⟩ := local_mass s (4/ε)
  refine ⟨2*m+1,Nat.succ_pos _,?_⟩
  filter_upwards [(growth s m).eventually_lt_const (by norm_num : (1:ℝ) < 2),
    (divergent s).eventually (eventually_ge_atTop (Renorm.weights c m / (ε/2)))]
    with n a b I F g
  rw [div_lt_iff₀ (Renorm.weights_pos _ _)] at a
  rw [div_le_iff₀ (half_pos p)] at b
  apply (collect F g U e).trans
  rw [div_div_eq_mul_div]
  linarith only [b,mul_lt_mul_of_pos_right a p]

/-- Uniformly over the period and the residue. No assumption on the
diameters of pieces in a renormalization is needed. -/
public theorem residue (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ L > 0, ∀ᶠ n in atTop, ∀ q ≥ L, ∀ r : ℕ,
      (∑ i ∈ Finset.range (n+1) with i ≡ r [MOD q], ‖dyn c i‖⁻¹) ≤
        ε * Renorm.weights c n := by
  obtain ⟨L,o,G⟩ := sparse s p
  refine ⟨L,o,?_⟩
  filter_upwards [G] with n h q v r
  apply h
  · intro i u j w l
    have z := (Finset.mem_filter.mp w).2.trans (Finset.mem_filter.mp u).2.symm
    exact (Nat.add_le_add_left v i).trans (le_of_not_gt fun t ↦ l.not_ge (z.le_of_lt_add t))
  exact fun i u ↦ Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp u).1)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
