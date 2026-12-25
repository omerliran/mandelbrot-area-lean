module

public import MandelbrotArea.HybridUniqueEnergy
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
# Parameter rigidity of a local conjugacy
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
/-- A local comparison suffices. Complex differentiability on the Julia
boundary is required only almost everywhere in planar measure. -/
public theorem Match.rigid (v : Match a b H) : a = b := by
  obtain ⟨g,m⟩ := v.realize
  obtain ⟨μ,C,j,h⟩ := v.square m
  obtain ⟨B,k⟩ := v.bounded
  obtain ⟨D,_,l⟩ := displacement v.left v.right k
  have n : ∀ z, ‖g z-z‖ ≤ D := by rw [m]; exact l
  have q : ∀ z, g (quad a z) = quad b (g z) := by rw [m]; exact v.equation
  apply h.parameter_eq n _ q
  have e : EqOn g H (body a) := by
    rw [m];exact fun z i ↦ agree b H i
  filter_upwards [h.differentiable g.continuous,v.conformal,
    (ae_restrict_iff' (body_compact v.left).measurableSet).mp (thick_ae (body a))]
    with z d c t
  by_cases r : z ∈ body a
  · exact complex_of_same (t r) r e d (c r)
  rw [m]
  exact (v.analytic z r).differentiableAt

/-- Geometric data that also pass through a composition of changes of
coordinates. -/
public structure Change (H : ℂ ≃ₜ ℂ) (S : Set ℂ) : Prop where
  bounded : ∃ C : ℝ, ∀ z, ‖H z-z‖ ≤ C
  scaled : ∀ L : ℝ, 1 ≤ L → ∃ C ≥ 1, ∀ x y z, dist x y ≤ L * dist x z →
    dist (H x) (H y) ≤ C * dist (H x) (H z)
  pulls : ∀ P : ℂ → Prop, (∀ᵐ z ∂volume, P z) → ∀ᵐ z ∂volume, P (H z)
  conformal : ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ H z

public lemma Change.trans (u : Change H S) (v : Change G₀ T) (r : MapsTo H S T) :
    Change (H.trans G₀) S := by
  refine ⟨?_,?_,fun P e ↦ u.pulls _ (v.pulls P e),?_⟩
  · obtain ⟨A,k⟩ := u.bounded
    obtain ⟨B,l⟩ := v.bounded
    refine ⟨B+A,fun z ↦ ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (l (H z)) (k z))
  · intro L p
    obtain ⟨A,d,i⟩ := u.scaled L p
    obtain ⟨B,t,j⟩ := v.scaled A d
    exact ⟨B,t,fun x y z m ↦ j _ _ _ (i _ _ _ m)⟩
  filter_upwards [u.conformal,u.pulls _ v.conformal] with z m t s
  exact (t (r s)).comp z (m s)

public lemma direct (v : Motion.Joined H) (k : ∃ B : ℝ, ∀ z, ‖H z-z‖ ≤ B)
    (d : ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ H z) : Change H S :=
  ⟨k,fun _ p ↦ v.scaled p,fun _ m ↦ v.ae_pull m,d⟩

public lemma reverse (v : Motion.Joined H) (k : ∃ B : ℝ, ∀ z, ‖H z-z‖ ≤ B)
    (d : ∀ᵐ z ∂volume, z ∈ S → DifferentiableAt ℂ H z) (r : H '' S = T) :
    Change H.symm T := by
  apply direct v.symm
  · obtain ⟨B,w⟩ := k
    exact ⟨B,fun z ↦ by simpa only [H.apply_symm_apply,norm_sub_rev] using w (H.symm z)⟩
  filter_upwards [v.symm.differentiable,v.symm.ae_pull d] with z l t s
  have e : H.symm z ∈ S := by
    rwa [← H.injective.mem_set_image,r,H.apply_symm_apply]
  have j : DifferentiableAt ℝ H.symm (H (H.symm z)) := by rwa [H.apply_symm_apply]
  simpa only [H.apply_symm_apply] using inverse_complex j (t e)

public lemma Change.same (v : Change H (body a)) (h : a ∈ M) (l : b ∈ M)
    (j : ∀ z, H z ∈ body b ↔ z ∈ body a) (o : IsOpen U) (i : body b ⊆ U)
    (q : ∀ z ∈ U, H.symm (quad b z) = quad a (H.symm z)) : a = b := by
  obtain ⟨A,p,s⟩ := v.scaled 3 (by norm_num)
  exact Match.rigid (H:=H) ⟨h,l,j,v.bounded,⟨U,o,i,q⟩,
    ⟨A,one_pos.trans_le p,s⟩,v.conformal⟩

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
