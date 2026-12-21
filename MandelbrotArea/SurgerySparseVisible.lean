module

public import MandelbrotArea.SurgerySparseOrbit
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
# Excluding a zero in the limiting weights and locating the trajectory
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


public lemma Bilateral.avoid (H : Bilateral c u b) (g : InfiniteReturns c)
    (p : b t ≠ 0) : u t ≠ c := by
  intro h
  have F := H.forward p
  rw [h] at F
  obtain ⟨n,j⟩ := ((divergent g).eventually
    (eventually_gt_atTop (∑' i, ‖mulAt c c i‖⁻¹))).exists
  exact j.not_ge (F.sum_le_tsum (Finset.range (n+1)) fun _ _ ↦ by positivity)

public lemma Bilateral.live (H : Bilateral c u b) (g : InfiniteReturns c) (t : ℤ) :
    b t ≠ 0 := by
  induction t using Int.induction_on with
  | zero => rw [H.unit]; exact one_ne_zero
  | succ i ih =>
    rw [H.factor i] at ih
    exact right_ne_zero_of_mul ih
  | pred i ih =>
    have h : u (-↑i-1) ≠ 0 := by
      intro y
      apply H.avoid g ih
      simpa [quad,y] using H.step (-↑i-1)
    rw [H.factor,sub_add_cancel]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h) ih

public lemma Bilateral.visible (H : Bilateral c u b) (g : InfiniteReturns c) (t : ℤ) :
    u t ∈ closure {p | Esc c p} := by
  apply Metric.mem_closure_iff.mpr
  intro R p
  by_contra! l
  obtain ⟨i,k⟩ := ((H.forward (H.live g t)).tendsto_atTop_zero.eventually_lt_const
    (show 0 < R/6 by positivity)).exists
  have reg : mulAt c (u t) i ≠ 0 := left_ne_zero_of_mul
    (show mulAt c (u t) i*b (t+i) ≠ 0 by rw [← H.chain]; exact H.live g t)
  rw [inv_eq_one_div,div_lt_div_iff₀ (norm_pos_iff.mpr reg)
    (by norm_num : (0:ℝ) < 6)] at k
  have diff : Differentiable ℂ ((quad c)^[i]) :=
    (show Differentiable ℂ (quad c) from fun z ↦ (quad_deriv _ z).differentiableAt).iterate i
  have r (y : ℂ) (v : y ∈ sphere (u t) (R/2)) : ‖(quad c)^[i] y‖ ≤ 3 := by
    by_contra! w
    have j := l y (show Esc c y from ⟨i,w.le⟩)
    rw [dist_comm,mem_sphere.mp v] at j
    linarith
  have w := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos p)
    diff.diffContOnCl r
  rw [(state c (u t) i).2.deriv,le_div_iff₀ (half_pos p)] at w
  change ‖mulAt c (u t) i‖ * _ ≤ _ at w
  linarith
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
