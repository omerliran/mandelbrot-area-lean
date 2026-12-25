module

public import MandelbrotArea.PerturbSquarePull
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
/-!
# Restoring a quadratic-like restriction in the original dynamical plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- Return from disk coordinates to the initial plane. All preimages
are taken in the same open buffer. No boundary extension of either
of the initial Riemann maps is required. -/
public theorem restore (u : DiskMap φ U) (v : DiskMap ψ V) (z : φ 0 = 0)
    (p : 0 < r) (q : r < R) (t : R < 1) (l : ball (g 0) (r^2) ⊆ disk)
    (m : closure (φ '' ball 0 R) ⊆ ψ '' ball (g 0) (r^2))
    (a : AnalyticOnNhd ℂ f (φ '' ball 0 R))
    (d : ∀ x ∈ ball 0 R, g x ∈ disk ∧ ψ (g x) = f (φ x))
    (b : (ball 0 R ∩ g ⁻¹' ball (g 0) (r^2)) ⊆ ball 0 ((r+R)/2))
    (h : ∃ α, DiskMap α (ball 0 R ∩ g ⁻¹' ball (g 0) (r^2)) ∧ α 0 = 0 ∧
      ∀ x ∈ disk, g (α x) = g 0 + ↑(r^2:ℝ)*x^2) :
    let W := φ '' ball 0 R
    let T := ψ '' ball (g 0) (r^2)
    closure (W ∩ f ⁻¹' T) ⊆ W ∧ QuadraticLike f (W ∩ f ⁻¹' T) T := by
  let D := ball 0 R ∩ g ⁻¹' ball (g 0) (r^2)
  let W := φ '' ball 0 R
  let Z := ψ '' ball (g 0) (r^2)
  have e : W ∩ f ⁻¹' Z = φ '' D := by
    ext y
    constructor
    · rintro ⟨⟨x,i,rfl⟩,j⟩
      obtain ⟨w,k,c⟩ := j
      have x₀ := v.bij.injOn (l k) (d x i).1 (c.trans (d x i).2.symm)
      exact ⟨x,⟨i,mem_preimage.mpr (x₀ ▸ k)⟩,rfl⟩
    rintro ⟨x,⟨i,j⟩,rfl⟩
    exact ⟨⟨_,i,rfl⟩,_,j,(d x i).2⟩
  have j : closure (W ∩ f ⁻¹' Z) ⊆ W := by
    rw [e]
    have k : (r+R)/2 < R := by linarith
    have i : closedBall (0:ℂ) ((r+R)/2) ⊆ disk := closedBall_subset_ball (k.trans t)
    exact (closure_mono (image_mono b)).trans
      ((closure_image (u.analytic.continuousOn.mono i)).trans (image_mono
        (closedBall_subset_ball k)))
  obtain ⟨o,c,_⟩ := buffer u t
  have y := v.openImage _ isOpen_ball l
  obtain ⟨k,x⟩ := proper c j a.continuousOn
  obtain ⟨α,h₀,h₁,h₂⟩ := h
  refine ⟨j,a.continuousOn.isOpen_inter_preimage o y,y,k,j.trans (subset_closure.trans m),
    a.mono inter_subset_left,fun _ i ↦ i.2,x,φ ∘ α,ψ ∘ (fun w : ℂ ↦ g 0 + ↑(r^2:ℝ)*w),
    ?_,change_chart v (translate (pow_pos p _) _) l,?_,?_⟩
  · rw [show W ∩ f ⁻¹' Z = φ '' D from e]
    exact change_chart u h₀ (inter_subset_left.trans (ball_subset_ball t.le))
  · rw [comp_apply,h₁,z]
  intro w i
  rw [comp_apply,comp_apply,← (d _ (h₀.bij.mapsTo i).1).2,h₂ w i]

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
