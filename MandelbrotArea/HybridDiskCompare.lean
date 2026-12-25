module

public import MandelbrotArea.ExitMotionConjugacy
public import MandelbrotArea.PlaneMotionCapture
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
# Conformal comparison of the two quadratic planes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace HybridDisk
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam Normalize Trail AccessPlane
variable {Φ Ψ H : ℂ ≃ₜ ℂ} {F : ℂ → ℂ → ℂ} {A B L : ℂ → Set ℂ}
  {J : ℂ → ℂ ≃ₜ ℂ} {h₀ : ℂ → ℂ} {m : ℕ}
variable {N : ℂ → ℂ → ℂ}
open LiftDisk Motion Variation Temperate
variable {P : ℂ × ℂ → ℂ → ℂ} {D : Set (ℂ × ℂ)} {W : Set ℂ}
  {γ : ℂ → ℂ × ℂ} {p : ℂ × ℂ} {H₁ H₂ G : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}
/-- Conjugating in the marked disks and matching the exterior
give an actual conjugacy on the quadratic planes. -/
public lemma compare (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (m : Model f U S Φ H₁ a) (l : Model g V T Ψ H₂ b)
    (k : Fits f g S Φ Ψ G) :
    ∀ z, (H₁.symm.trans (G.trans H₂)) (quad a z) =
      quad b ((H₁.symm.trans (G.trans H₂)) z) := by
  have p (x) : G (plane f S Φ x) = plane g T Ψ (G x) := by
    by_cases i : x ∈ S
    · have j := (carries d e k.out x).mpr i
      simpa only [plane,piecewise,i,j,ite_true] using k.inside x i
    have j := mt (carries d e k.out x).mp i
    simp only [plane,piecewise,i,j,ite_false]
    rw [k.out x i]
    simp only [outer,Ψ.apply_symm_apply]
    exact k.out _ (progress d i).1 |>.trans (by rw [outer,Φ.apply_symm_apply])
  intro z
  obtain ⟨x,rfl⟩ := H₁.surjective z
  simp only [Homeomorph.trans_apply,← m.relation,H₁.symm_apply_apply,p,l.relation]

/-- A conjugacy conformal near infinity is conformal on the
escaping basin when the base critical orbit stays bounded. -/
public lemma propagate (m : (0:ℂ) ∈ boundedSet a)
    (q : ∀ z, H (quad a z) = quad b (H z))
    (e : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H z)
    (i : x ∉ boundedSet a) : DifferentiableAt ℂ H x := by
  have j (y : ℂ) (k : y ∉ boundedSet a) : quad a y ∉ boundedSet a := by
    rintro ⟨t,w⟩
    apply k
    refine ⟨max ‖y‖ t,fun n ↦ ?_⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (w n).trans (le_max_right _ _)
  by_contra h
  have u (n : ℕ) : (quad a)^[n] x ∉ boundedSet a ∧
      ¬DifferentiableAt ℂ H ((quad a)^[n] x) := by
    induction n with
    | zero => exact ⟨i,h⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      refine ⟨j _ ih.1,fun d ↦ ih.2 (Motion.conformal_preimage q (fun v ↦ ih.1 ?_) d)⟩
      rw [H.injective (v.trans (pin_origin q).symm)]
      exact m
  exact i ⟨R,fun n ↦ mem_closedBall_zero_iff.mp
    (not_not.mp (fun l ↦ (u n).2 (e _ l)))⟩

end HybridDisk
end
end MandelbrotArea.Periods.Parapuzzle
