module

public import MandelbrotArea.HybridUniqueRelative
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Control at all marks of the original set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- A hybrid comparison with only local dynamics. The equation is
written in the direction used for the exterior estimate. -/
public structure Match (a b : ℂ) (H : ℂ ≃ₜ ℂ) : Prop where
  left : a ∈ M
  right : b ∈ M
  carries : ∀ z, H z ∈ body b ↔ z ∈ body a
  bounded : ∃ C : ℝ, ∀ z, ‖H z-z‖ ≤ C
  near : ∃ U : Set ℂ, IsOpen U ∧ body b ⊆ U ∧
    ∀ z ∈ U, H.symm (quad b z) = quad a (H.symm z)
  triples : ∃ A > 0, ∀ x y z, dist x y ≤ 3 * dist x z →
    dist (H x) (H y) ≤ A * dist (H x) (H z)
  conformal : ∀ᵐ z ∂volume, z ∈ body a → DifferentiableAt ℂ H z

public lemma Match.back (v : Match a b H) (z : ℂ) : H.symm z ∈ body a ↔ z ∈ body b := by
  rw [← v.carries,H.apply_symm_apply]

/-- Relative control with respect to *every* point of the filled set. -/
public theorem Match.relative (v : Match a b H) :
    ∃ A > 0, ∀ z x, x ∈ body a →
      dist (replace a b H z) (H z) ≤ A * dist (H z) (H x) := by
  obtain ⟨B,k⟩ := v.bounded
  obtain ⟨U,o,i,q⟩ := v.near
  have s : MapsTo H.symm (body b)ᶜ (body a)ᶜ := fun z d ↦ mt (v.back z).mp d
  have d (z) : ‖H.symm z-z‖ ≤ B := by
    simpa only [H.apply_symm_apply,norm_sub_rev] using k (H.symm z)
  obtain ⟨r,C,p,t,u,m⟩ := approach v.left v.right H.symm.continuous s d o i q
  obtain ⟨R,j,l⟩ := exists_between (max_lt p u)
  obtain ⟨j₀,j₁⟩ := max_lt_iff.mp j
  have b₀ : 0 ≤ B := (norm_nonneg _).trans (k 0)
  have r₀ := t.trans_lt j₁
  have r₁ : C/R < 1 := (div_lt_one r₀).mpr j₁
  have b₁ := sub_pos.mpr r₁
  obtain ⟨D,e,h⟩ := displacement v.left v.right k
  obtain ⟨δ,w,y⟩ := (body_compact v.right).exists_thickening_subset_open
    (isOpen_lt (continuous_const (y:=R)) (value_cont b))
    (fun z a₀ ↦ show R < value b z by rwa [(Julia.body_iff v.right).mp a₀])
  let T := 4/(1-C/R)^2
  have l₀ : 0 < T := by unfold T; positivity
  let L := (D+B)/δ
  have l₁ : 0 < L := by unfold L; positivity
  refine ⟨T+L,by positivity,fun z x a₀ ↦ ?_⟩
  by_cases a₁ : z ∈ body a
  · rw [replace,ite_eq_left a₁,dist_self]
    exact mul_nonneg (by positivity) dist_nonneg
  have a₂ := mt (v.carries z).mp a₁
  have a₃ := (v.carries x).mpr a₀
  by_cases e₀ : R < value b (H z)
  · have n : ‖mobius (Julia.coord b (H z)) (Julia.coord a z)‖ ≤ C/R*R := by
      rw [div_mul_cancel₀ _ r₀.ne']
      simpa only [H.symm_apply_apply] using m _ a₂ (j₀.trans e₀)
    have f := coordinate v.right (parameter v.right a₂) (parameter v.left a₁)
      a₃ r₀ (by rwa [coord_norm]) r₁ n
    rw [replace,ite_eq_right a₁]
    rw [invert v.right a₂] at f
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right l₁.le) dist_nonneg)
  have g : δ ≤ dist (H z) (H x) := le_of_not_gt fun b₂ ↦
    e₀ (y (mem_thickening_iff.mpr ⟨H x,a₃,b₂⟩))
  calc
    _ ≤ dist (replace a b H z) z + dist z (H z) := dist_triangle _ _ _
    _ ≤ D + B := by rw [dist_comm z,dist_eq_norm,dist_eq_norm]; exact add_le_add (h _) (k _)
    _ = L * δ := (div_mul_cancel₀ _ w.ne').symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left l₀.le) g w.le (by positivity)

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
