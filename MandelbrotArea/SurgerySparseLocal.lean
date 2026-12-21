module

public import MandelbrotArea.SurgerySparseRelative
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
# A uniform lower bound on neighboring reciprocal mass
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


public lemma relative_step (s : InfiniteReturns c) (l : m ≤ i)
    (v : -(m:ℤ) ≤ t) (y : t < m) :
    critical ((i:ℤ)+(t+1)).toNat c = quad c (critical ((i:ℤ)+t).toNat c) ∧
    relative c i m t = 2*critical ((i:ℤ)+t).toNat c*relative c i m (t+1) := by
  have u := Finset.mem_Icc.mpr (show -(m:ℤ) ≤ t ∧ t ≤ (m:ℤ) by omega)
  have w := Finset.mem_Icc.mpr (show -(m:ℤ) ≤ t+1 ∧ t+1 ≤ (m:ℤ) by omega)
  have j : ((i:ℤ)+(t+1)).toNat = ((i:ℤ)+t).toNat+1 := by omega
  constructor
  · rw [j,critical_eq,critical_eq,iterate_succ_apply']
  rw [relative,ite_eq_left u,relative,ite_eq_left w,j,← mul_div_assoc,
    div_eq_div_iff (s.nonzero _) (s.nonzero _),dyn_succ]
  ring

/-- Every summand eventually has arbitrarily many times its weight
in an interval of fixed length around it, uniformly in its position. -/
public theorem local_mass (s : InfiniteReturns c) (A : ℝ) :
    ∃ m, ∀ i ≥ m, A * ‖dyn c i‖⁻¹ < ∑ j ∈ interval i m, ‖dyn c j‖⁻¹ := by
  by_contra! h
  choose i l y using h
  apply bounded_paths (A:=A) s (fun m t ↦ critical (((i m:ℤ)+t).toNat) c)
    (fun m ↦ relative c (i m) m) (fun _ _ ↦ critical_in_orbit _ _)
  · intro m
    simp [relative,s.nonzero,div_self]
  · intro t
    filter_upwards [eventually_gt_atTop t.natAbs] with m k
    exact relative_step s (l m) (by omega) (by omega)
  intro m J
  refine (relative_bound (l m) J).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))).mp (by
    rw [div_eq_mul_inv]; exact y m)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
