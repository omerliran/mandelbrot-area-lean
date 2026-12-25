module

public import MandelbrotArea.ExitMotionCore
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
# The full degree-two fiber lies inside the marked disk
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
/-- A noncritical point in the disk of radius four has both inverse
images inside the gluing disk. No relative preimage can lie outside. -/
public lemma Cell.inside (d : Cell f U V S Φ) (j : ‖Φ y‖ < 4) (u : y ≠ f 0) :
    y ∈ V ∧ ∀ x ∈ U, f x = y → x ∈ S := by
  obtain ⟨H,w,m⟩ := d.model
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (H y - w) (by decide : 0 < 2)
  have a (v : ℂ) (l : v^2 = H y - w) :
      H.symm v ∈ S ∧ H.symm v ∈ U ∧ f (H.symm v) = y := by
    have k : plane f S Φ (H.symm v) = y := by
      apply H.injective
      rw [m.relation,H.apply_symm_apply,quad,l,sub_add_cancel]
    have i := inward d.frame (by rw [k];exact j)
    exact ⟨i,d.frame.compact (subset_closure i),by simpa [plane,i] using k⟩
  obtain ⟨i,b,c⟩ := a z h
  obtain ⟨j₀,b₀,c₀⟩ := a (-z) (by rwa [neg_sq])
  have p : Duo f U y (H.symm z) (H.symm (-z)) := by
    refine ⟨⟨b,c⟩,⟨b₀,c₀⟩,fun e ↦ u ?_⟩
    rw [← c,neg_eq_self.mp (H.symm.injective e).symm,← m.chart.zero,H.symm_apply_apply,m.chart.zero]
  refine ⟨c ▸ d.ql.maps b,?_⟩
  intro v l r
  exact (p.exhaust d.ql l r).elim (fun e ↦ e.symm ▸ i) (fun e ↦ e.symm ▸ j₀)

/-- Families restricted to a parameter disk, with the exterior
coordinates varying holomorphically in the inverse direction. -/
public structure Family (F : ℂ → ℂ → ℂ) (A B L : ℂ → Set ℂ)
    (J : ℂ → ℂ ≃ₜ ℂ) (r R : ℝ) : Prop where
  panel : Panel F A B 0 r
  cell : ∀ t ∈ ball (0:ℂ) r, Cell (F t) (A t) (B t) (L t) (J t)
  exterior : ∀ z, AnalyticOnNhd ℂ (fun t ↦ (J t).symm z) (ball (0:ℂ) r)
  fixed : ∀ t ∈ ball (0:ℂ) r, ∀ z, R ≤ ‖z‖ → J t z = z
  bound : ∀ t ∈ ball (0:ℂ) r, ∀ z ∈ L t, ‖z‖ < R

public lemma Family.origin (d : Family F A B L J r R) : (0:ℂ) ∈ ball (0:ℂ) r :=
  mem_ball_self d.panel.pos

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
