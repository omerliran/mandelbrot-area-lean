module

public import MandelbrotArea.AttractingLabelSelect
public import MandelbrotArea.CenterDiskPair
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
# The exact outer radius for a first exit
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
/-- A marked quadratic-like map with connected filled set and a
quadratic model of the global gluing. -/
public structure Cell (f : ℂ → ℂ) (U V S : Set ℂ) (Φ : ℂ ≃ₜ ℂ) : Prop where
  ql : QuadraticLike f U V
  frame : Frame f U S Φ
  connected : (0:ℂ) ∈ filled f U
  model : ∃ (H : ℂ ≃ₜ ℂ) (w : ℂ), Model f U S Φ H w

public lemma small (d : Frame f U S Φ) (i : x ∈ S) : ‖Φ x‖ < 2 :=
  mem_ball_zero_iff.mp (show Φ x ∈ ball (0:ℂ) 2 from d.round ▸ mem_image_of_mem _ i)

public lemma inward (d : Frame f U S Φ) (i : ‖Φ (plane f S Φ x)‖ < 4) : x ∈ S := by
  by_contra a
  have y := Normalize.outside d a
  simp only [plane,piecewise,a,ite_false,outer,Φ.apply_symm_apply,norm_pow] at i
  nlinarith

/-- An exterior value of radius at least four already has two
distinct exterior inverse images. They exhaust the quadratic fiber. -/
public lemma Cell.core (d : Cell f U V S Φ) (i : x ∈ S) : ‖Φ (f x)‖ < 4 := by
  by_contra! k
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (Φ (f x)) (by decide : 0 < 2)
  rw [← h,norm_pow] at k
  have v : 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have a := unround d.frame v
  have b := unround d.frame (show 2 ≤ ‖-z‖ by rwa [norm_neg])
  obtain ⟨H,w,m⟩ := d.model
  have r (u : ℂ) (j : Φ.symm u ∉ S) (l : u^2 = Φ (f x)) :
      H (Φ.symm u) = -H x := by
    have p : plane f S Φ (Φ.symm u) = plane f S Φ x := by
      simp [plane,j,i,outer,l]
    have t := congrArg H p
    rw [m.relation,m.relation,quad,quad] at t
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel t)).resolve_left
      (fun q ↦ j ((H.injective q).symm ▸ i))
  have l := Φ.symm.injective (H.injective ((r z a h).trans
    (r (-z) b (by rwa [neg_sq])).symm))
  rw [neg_eq_self.mp l.symm,norm_zero] at v
  norm_num at v

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
