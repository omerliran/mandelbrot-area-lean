module

public import MandelbrotArea.SurgeryTails
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A parameter chart from a normalized center distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- A single affine coordinate may normalize both marked points. -/
@[expose] public def affine (a c : ℂ) (u : c ≠ a) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (c-a) (sub_ne_zero.mpr u)).trans (Homeomorph.addLeft a)

public lemma affine_value (u : c ≠ a) (z : ℂ) : affine a c u z = a + (c-a)*z := rfl

public lemma affine_polar (u : c ≠ a) (r : ℝ) : Polar (affine a c u) r := by
  constructor
  · refine Eventually.of_forall fun s ↦ ?_
    apply ContDiffOn.absolutelyContinuousOnInterval
    have t : ContDiff ℝ 1 (circleMap 0 s) := contDiff_circleMap _ _
    exact (contDiff_const.add (contDiff_const.mul t)).contDiffOn
  refine Eventually.of_forall fun t ↦ ?_
  apply ContDiffOn.absolutelyContinuousOnInterval
  have l : ContDiff ℝ 1 (fun s ↦ circleMap 0 s t) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact (contDiff_const.add (contDiff_const.mul l)).contDiffOn

public lemma affine_regular (u : c ≠ a) (r : ℝ) :
    Distortion.Regular (affine a c u) r (fun _ ↦ 1) := by
  have d (z : ℂ) : DifferentiableAt ℂ (affine a c u) z :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
  have p := affine_polar u r
  have e := Estimate.constant r zero_le_one
  exact ⟨p.circles,p.rays,Eventually.of_forall fun z ↦ (d z).restrictScalars ℝ,
    e.cost,e.nonneg,Eventually.of_forall fun z ↦ Dilatation.holomorphic (d z)⟩

/-- An actual chart, with integral bounded by the full source area.
This lemma is also valid when c lies in the component of the center,
provided it is not the center itself. -/
public theorem affine_chart (v : c ≠ (central V).val) (e : 0 < B)
    (u : dist c (central V).val * jac V ≤ B) :
    Distortion.Chart c V (1/(4*B)) (16*π) := by
  have j := jac_pos V
  refine ⟨_,_,affine_regular v _,by simp [affine_value],
    ⟨1,by norm_num,by simp [affine_value]⟩,?_,?_⟩
  · intro z m
    apply (center_estimate V).1
    rw [mem_ball,affine_value,dist_eq_norm,add_sub_cancel_left,norm_mul,
      ← dist_eq_norm,lt_div_iff₀ (by positivity : 0 < 4*jac V)]
    have w := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp (mem_ball_zero_iff.mp m)
    linarith only [w,mul_le_mul_of_nonneg_right u (norm_nonneg z)]
  simpa only [mul_one] using (Estimate.constant (1/(4*B)) zero_le_one).upper

public theorem chart_at_center (u : c ∉ attracting) (v : 0 < B)
    (e : dist c (central V).val * jac V ≤ B) :
    Distortion.Chart c V (1/(4*B)) (16*π) :=
  affine_chart (dist_pos.mp (center_dist_pos u V)) v e

end
end MandelbrotArea.Periods.Surgery
