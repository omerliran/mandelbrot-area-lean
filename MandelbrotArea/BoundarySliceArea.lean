module

public import MandelbrotArea.BoundarySliceLight
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# A light map on an open set must hit interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LevelLine
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
/-- Local dimension obstruction. Discrete fibers over an open part of
the plane cannot all land in a closed set with empty interior. -/
public theorem no_open (d : IsClosed E) (h : interior E = ∅)
    (j : U ∈ 𝓝 x) (c : ContinuousOn f U) (m : MapsTo f U E)
    (i : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, f w = f z → w = z) : False := by
  obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp (inter_mem j
    (show {w | f w = f x → w = x} ∈ 𝓝 x from i x (mem_of_mem_nhds j)))
  have o : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  obtain ⟨y,v,b⟩ := (o.and ((show ∀ᶠ y in 𝓝 x, y ∈ ball x r from ball_mem_nhds x p).filter_mono
    nhdsWithin_le_nhds)).exists
  have n : f y ≠ f x := fun e ↦ v ((l b).2 e)
  let A := fun z : ℂ ↦ (z+1) * (y-x) / 2 + x
  have s : Continuous A := by unfold A;fun_prop
  have t : Injective A := by
    intro a b w
    exact add_right_cancel (mul_right_cancel₀ (sub_ne_zero.mpr v)
      ((div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp (add_right_cancel w)))
  have k (z) (g : z ∈ closedBall (0:ℂ) 1) : A z ∈ U := by
    have u : ‖z+1‖ ≤ 2 := by linarith [norm_add_le z 1,mem_closedBall_zero_iff.mp g,norm_one (α:=ℂ)]
    apply (l.trans inter_subset_left)
    rw [mem_ball,dist_eq_norm]
    unfold A
    rw [add_sub_cancel_right,norm_div,norm_mul,Complex.norm_ofNat]
    have a := mem_ball.mp b
    rw [dist_eq_norm] at a
    linarith [mul_le_mul_of_nonneg_right u (norm_nonneg (y-x))]
  let B := (Homeomorph.subRight (f x)).trans
    (Homeomorph.mulRight₀ (f y - f x)⁻¹ (inv_ne_zero (sub_ne_zero.mpr n)))
  have q : interior (B '' E) = ∅ := by rw [← B.image_interior,h,image_empty]
  have u : A 1 = y := by unfold A;ring
  have w : A (-1) = x := by simp [A]
  have a₀ : B (f x) = 0 := by simp [B]
  have b₀ : B (f y) = 1 := by
    change (f y - f x)*(f y - f x)⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr n)
  apply distinct (B.isClosedMap _ d) q (f:=B ∘ f ∘ A)
    (B.continuous.comp_continuousOn (c.comp s.continuousOn k))
    (fun z g ↦ mem_image_of_mem B (m (k z g)))
  · intro z g
    filter_upwards [s.continuousAt.eventually (i _ (k z g))] with w l
    exact fun e ↦ t (l (B.injective e))
  simp [Function.comp_apply,u,w,a₀,b₀]

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
