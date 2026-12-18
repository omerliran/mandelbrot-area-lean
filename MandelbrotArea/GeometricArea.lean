module

public import MandelbrotArea.AnalyticCollar
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Geometric truncation errors from a continuation width

Only a uniform bound on the analytic continuation is used.
The disk outside the unit circle need not map injectively.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Collar
open Arc
variable {U : ↑components} {r : ℝ}

@[expose] public def sumTo (U : ↑components) (N : ℕ) :=
  ∑ i ∈ Finset.range N, centerTerm (central U) i

@[expose] public def tailCost (r : ℝ) (N : ℕ) :=
  36*π/r*((1+r)⁻¹)^N * (1-(1+r)⁻¹)⁻¹

public lemma area_sum (U : ↑components) :
    HasSum (centerTerm (central U)) (volume.real U.val) := by
  have t := center_hasSum (central U)
  rwa [central_spec] at t

variable (h : Collar U r)
include h

public theorem coefficients (n : ℕ) :
    ‖coefficient (central U) n‖ ≤ 6/(1+r)^n := by
  have p := h.pos
  have l : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  have e : DiffContOnCl ℂ (extended U) (ball 0 (1+r)) :=
    (h.analytic.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show 0 < 1+r by linarith) e (fun _ hz ↦ h.bound (sphere_subset_closedBall hz))
  rw [coefficient,l.iteratedDeriv_eq n,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)]
  exact b.trans_eq (by ring)

public theorem term (n : ℕ) :
    centerTerm (central U) n ≤ 36*π/r*((1+r)⁻¹)^n := by
  have p := h.pos
  have l : (n:ℝ)*r ≤ (1+r)^n := by
    linarith [one_add_mul_le_pow (show -2 ≤ r by linarith) n]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h.coefficients n) 2) (show 0 ≤ π*n by positivity)
  refine e.trans ?_
  rw [inv_pow,div_pow]
  field_simp
  linarith

public theorem tail (N : ℕ) :
    volume.real U.val - sumTo U N ∈ Icc 0 (tailCost r N) := by
  have t := (hasSum_nat_add_iff' N).mpr (area_sum U)
  have l : 1 < 1+r := by linarith [h.pos]
  have p := zero_lt_one.trans l
  have b := (hasSum_geometric_of_lt_one (show 0 ≤ (1+r)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ l)).mul_left (36*π/r*((1+r)⁻¹)^N)
  refine ⟨t.nonneg fun i ↦ by unfold centerTerm; positivity,sub_nonneg.mp ((b.sub t).nonneg ?_)⟩
  intro i
  rw [sub_nonneg,mul_assoc,← pow_add,add_comm N]
  exact h.term _

end Collar

end
end MandelbrotArea.Periods
