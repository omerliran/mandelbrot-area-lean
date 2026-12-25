module

public import MandelbrotArea.ExitMotionPlane
public import MandelbrotArea.ExitMotionDense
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
# Extending the conjugacy by homeomorphisms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LiftDisk
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam Normalize Trail AccessPlane
variable {Φ Ψ H : ℂ ≃ₜ ℂ} {F : ℂ → ℂ → ℂ} {A B L : ℂ → Set ℂ}
  {J : ℂ → ℂ ≃ₜ ℂ} {h₀ : ℂ → ℂ} {m : ℕ}
variable {N : ℂ → ℂ → ℂ}
/-- For a dense motion supported in a disk, the extensions are
onto and form a holomorphic disk of homeomorphisms of the plane. -/
public theorem Supported.extend (d : Supported E N r R) :
    ∃ X : ℂ → ℂ ≃ₜ ℂ, Variation.Disk X r ∧
      ∀ t ∈ ball (0:ℂ) r, EqOn (X t) (N t) E := by
  have m (t) (i : t ∈ ball (0:ℂ) r) :
      ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = motionExt E N t := by
    refine onto (R:=R) (d.continuous i)
      (fun x y e ↦ d.extension.inj t i (mem_univ x) (mem_univ y) e) ?_
    intro x j
    obtain ⟨a,b⟩ := d.far x j
    exact (d.agree i a).trans (b _ i)
  choose! X h using m
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro z
    rw [h 0 (mem_ball_self d.motion.R_pos)]
    exact d.extension.base _ (mem_univ _)
  · intro z t i
    exact (d.extension.analytic z (mem_univ z) t i).congr
      ((isOpen_ball.eventually_mem i).mono fun a j ↦ congrFun (h a j).symm z)
  intro t i x j
  exact (congrFun (h t i) x).trans (d.agree i j)

/-- The escaping conjugacy on any dense set extends to the full
interior of the gluing disk. -/
public theorem fit (d : Cell f U V S Φ) (e : Cell g X T E Ψ)
    (l : Dense (filled f U)ᶜ) (u : ∀ x ∉ S, H x = Ψ.symm (Φ x))
    (b : ∀ x ∈ S, x ∉ filled f U → H (f x) = g (H x)) : Fits f g S Φ Ψ H := by
  have j : EqOn ((H : ℂ → ℂ) ∘ f) (g ∘ H) (S ∩ (filled f U)ᶜ) :=
    fun _ m ↦ b _ m.1 m.2
  have a : ContinuousOn f S :=
    d.ql.analytic.continuousOn.mono (subset_closure.trans d.frame.compact)
  have q : MapsTo H S X := fun _ m ↦
    e.frame.compact (subset_closure ((carries d.frame e.frame u _).mpr m))
  have k := j.of_subset_closure (H.continuous.comp_continuousOn a)
    (e.ql.analytic.continuousOn.comp H.continuous.continuousOn q) inter_subset_left
    (fun z m ↦ d.frame.open_disk.inter_closure ⟨m,l z⟩)
  exact ⟨u,fun _ m ↦ k m⟩

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
