module

public import MandelbrotArea.SurgeryDilate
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
# Exact distortion transfer along an implicit parameter mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Asymptotics

variable {F : ℂ × ℂ → ℂ}

/-- Real differential of a slice, with the parameter held fixed. -/
@[expose] public def slice (F : ℂ × ℂ → ℂ) (t x : ℂ) : PlaneMap :=
  fderiv ℝ (fun w ↦ F (t,w)) x

/-- A local relation for a continuous parameter selection. Transversality
is required only at the selected point and only in the complex parameter. -/
public structure Mark (f : ℂ → ℂ) (x : ℂ) (F : ℂ × ℂ → ℂ) (a : ℂ) : Prop where
  graph : ∀ᶠ y in 𝓝 x, F (f y,y) = 0
  joint : DifferentiableAt ℝ F (f x,x)
  parameter : HasDerivAt (fun t ↦ F (t,x)) a (f x)
  regular : a ≠ 0

public lemma Mark.differential (g : Mark f x F a) (z w : ℂ) :
    fderiv ℝ F (f x,x) (z,w) = a*z + slice F (f x) x w := by
  have b := (g.joint.hasFDerivAt.comp (f x)
    ((hasFDerivAt_id (𝕜:=ℝ) (f x)).prodMk (hasFDerivAt_const x (f x)))).fderiv
  have d := (g.joint.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) (f x) x).prodMk (hasFDerivAt_id x))).fderiv
  have u := complex_slope g.parameter
  have e : fderiv ℝ F (f x,x) (z,0) = a*z := by
    have h := congrArg (fun L : PlaneMap ↦ L z) (b.symm.trans u)
    simpa using h
  have h : fderiv ℝ F (f x,x) (0,w) = slice F (f x) x w := by
    have h := congrArg (fun L : PlaneMap ↦ L w) d.symm
    simpa [slice,Function.comp_def] using h
  rw [← e,← h,← map_add]
  simp

public lemma Mark.error (g : Mark f x F a) (p : ContinuousAt f x) :
    (fun y ↦ a*(f y-f x) + slice F (f x) x (y-x)) =o[𝓝 x]
      (fun y ↦ (f y-f x,y-x)) := by
  have q : Tendsto (fun y ↦ (f y,y)) (𝓝 x) (𝓝 (f x,x)) :=
    p.prodMk continuousAt_id
  have e := (g.joint.hasFDerivAt.isLittleO.comp_tendsto q).neg_left
  refine e.congr' ?_ EventuallyEq.rfl
  filter_upwards [g.graph] with y hy
  simp only [comp_apply,hy,g.graph.self_of_nhds,sub_self,zero_sub,neg_neg]
  exact g.differential _ _

public lemma Mark.bound (g : Mark f x F a) (p : ContinuousAt f x) :
    (fun y ↦ (f y-f x,y-x)) =O[𝓝 x] (fun y ↦ y-x) := by
  let A := slice F (f x) x
  have b := norm_pos_iff.mpr g.regular
  apply isBigO_iff.mpr
  refine ⟨1 + 2*‖A‖/‖a‖,?_⟩
  filter_upwards [(g.error p).def (half_pos b)] with y e
  simp only [Prod.norm_mk] at e ⊢
  rcases le_total ‖f y-f x‖ ‖y-x‖ with s|s
  · rw [max_eq_right s]
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity)
  rw [max_eq_left s] at e ⊢
  have d := norm_le_norm_sub_add (a * (f y-f x)) (-A (y-x))
  rw [norm_mul, sub_neg_eq_add, norm_neg] at d
  have v := d.trans (add_le_add e (A.le_opNorm _))
  apply le_of_mul_le_mul_left _ b
  field_simp
  linarith only [v,mul_nonneg b.le (norm_nonneg (y-x))]

/-- The chosen parameter is differentiable without any regularity of the
motion away from the graph beyond the derivative at this point. -/
public theorem Mark.derivative (g : Mark f x F a) (p : ContinuousAt f x) :
    HasFDerivAt f ((-a⁻¹) • slice F (f x) x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have e := ((g.error p).trans_isBigO (g.bound p)).const_mul_left a⁻¹
  refine e.congr (fun y ↦ ?_) (fun _ ↦ rfl)
  rw [mul_add,inv_mul_cancel_left₀ g.regular,smul_apply,
    smul_eq_mul,neg_mul,sub_neg_eq_add]

/-- No lower bound on the transverse speed enters the distortion. -/
public theorem Mark.distortion (g : Mark f x F a) (p : ContinuousAt f x) :
    Dilatation (fderiv ℝ f x) B ↔ Dilatation (slice F (f x) x) B := by
  rw [(g.derivative p).fderiv]
  exact scale_iff (neg_ne_zero.mpr (inv_ne_zero g.regular))

end
end MandelbrotArea.Periods.Surgery
