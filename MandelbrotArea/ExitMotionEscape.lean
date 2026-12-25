module

public import MandelbrotArea.ExitMotionCollision
public import MandelbrotArea.HolomorphicMotion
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
# Motion of the whole escaping set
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
public lemma Track.out (d : Family F A B L J r R) (p : Track F L J r f)
    (j : f 0 ∉ L 0) :
    f a = (J a).symm (J 0 (f 0)) := by
  cases p with
  | ray x u => rw [Homeomorph.apply_symm_apply]
  | back _ _ b => exact (j (b _ d.origin).1).elim

public lemma Track.next (d : Family F A B L J r R) (p : Track F L J r f)
    (j : f 0 ∈ L 0) :
    ∃ g, Track F L J r g ∧ ∀ a ∈ ball (0:ℂ) r, F a (f a) = g a := by
  cases p with
  | ray x u => exact (unround (d.cell 0 d.origin).frame u j).elim
  | back q _ b => exact ⟨_,q,fun _ i ↦ (b _ i).2⟩

/-- The exterior formula and the return equation hold on the full
escaping set before taking any spatial limits. -/
public theorem Family.motion (d : Family F A B L J r R) :
    ∃ M : ℂ → ℂ → ℂ, HolomorphicMotion 0 r (filled (F 0) (A 0))ᶜ M ∧
      ∀ t ∈ ball (0:ℂ) r,
        (∀ x ∉ L 0, M t x = (J t).symm (J 0 x)) ∧
        ∀ x ∈ L 0, x ∉ filled (F 0) (A 0) → M t (F 0 x) = F t (M t x) := by
  choose! Y b c using fun x (i : x ∉ filled (F 0) (A 0)) ↦ d.exists_track i
  refine ⟨fun t x ↦ Y x t,⟨d.panel.pos,c,fun x i ↦ (b x i).analytic d,?_⟩,?_⟩
  · intro t i x j y k e
    exact (c x j).symm.trans (((b x j).same d (b y k) i e d.origin).trans (c y k))
  intro t i
  constructor
  · intro x j
    have h : x ∉ filled (F 0) (A 0) := fun u ↦ j ((d.cell _ d.origin).frame.contains u)
    exact ((b x h).out d (a:=t) (by rwa [c x h])).trans (by rw [c x h])
  intro x j h
  obtain ⟨g,p,l⟩ := (b x h).next d (by rwa [c x h])
  have u : F 0 x = g 0 := by simpa only [c x h] using l 0 d.origin
  have v : F 0 x ∉ filled (F 0) (A 0) := by rw [u];exact p.escapes d d.origin
  exact ((b _ v).same d p d.origin ((c _ v).trans u) i).trans (l _ i).symm

end LiftDisk
end
end MandelbrotArea.Periods.Parapuzzle
