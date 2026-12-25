module

public import MandelbrotArea.LittleBoundaryConstant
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
# Uniform separation for two different exterior coordinates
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
public lemma ext_power (h : a ∈ M) (v : z ∈ ann) :
    quad a (external a z) = external a (z^2) :=
  quad_external_of_ext v.1 (by rw [critical_height h]; exact v.2)

/-- Comparing two different exterior coordinates, in the direction
from the second label back to the first. -/
public theorem approach (h : a ∈ M) (l : b ∈ M) (d : Continuous f)
    (m : MapsTo f (body b)ᶜ (body a)ᶜ) (k : ∀ z, ‖f z-z‖ ≤ B)
    (o : IsOpen U) (i : body b ⊆ U) (q : ∀ z ∈ U, f (quad b z) = quad a (f z)) :
    ∃ r C : ℝ, r < 1 ∧ 0 ≤ C ∧ C < 1 ∧ ∀ z ∉ body b, r < value b z →
      ‖mobius (Julia.coord b z) (Julia.coord a (f z))‖ ≤ C := by
  let W := fun z ↦ Julia.coord a (f (external b z))
  have s : MapsTo W ann ann := fun _ v ↦ parameter h (m (exterior l v))
  have c : ContinuousOn W ann := fun _ v ↦
    ((coord_cont h (m (exterior l v))).comp (f:=fun y ↦ f (external b y))
      (d.continuousAt.comp (external_cont l v.1 v.2))).continuousWithinAt
  have e (z) (v : z ∈ ann) : external a (W z) = f (external b z) :=
    invert h (m (exterior l v))
  obtain ⟨D,p,u⟩ := offset l
  obtain ⟨L,t,v⟩ := offset h
  have y : 0 ≤ B := (norm_nonneg _).trans (k 0)
  have r₀ (z) (j : z ∈ ann) : ‖(W z)⁻¹-z⁻¹‖ ≤ L+(B+D) := by
    have n := v _ (s j)
    rw [e z j,norm_sub_rev] at n
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add n
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (k _) (u z j))))
  obtain ⟨r,p₀,j,w⟩ := threshold l o i
  obtain ⟨g,j₀,v₀⟩ := ratio s c (by positivity : 0 < L+(B+D)) r₀
  have t₀ (z) (r₁ : z ∈ band r) : W (z^2) = (W z)^2 := by
    have j₁ := band_sub p₀ r₁
    have n := ext_power h (s j₁)
    rw [e _ j₁] at n
    change Julia.coord a (f (external b (z^2))) = _
    rw [← ext_power l j₁,q _ (w _ (by rw [slice_value l j₁.1 j₁.2];exact r₁.1)),
      n,Backward.Tube.Slice.inverse h (ann_square (s j₁))]
  obtain ⟨C,g₀,g₁,w₀⟩ := controlled p₀ j s c j₀ v₀ t₀
  refine ⟨r,C,j,g₀,g₁,fun z r₂ r₃ ↦ ?_⟩
  have a₀ : Julia.coord b z ∈ band r := by
    rw [band,mem_ofPred_eq,coord_norm]
    exact ⟨r₃,lt_of_le_of_ne (value_le _ _) (mt (Julia.body_iff l).mpr r₂)⟩
  simpa only [W,invert l r₂] using w₀ _ a₀

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
