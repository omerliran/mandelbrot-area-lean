module

public import MandelbrotArea.HybridDiskCompare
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
# Restriction to arbitrary parameter lines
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
/-- Restriction of the actual analytic family to a holomorphic disk. -/
public lemma restrict (d : Region P D W T) (l : 0 < r)
    (o : AnalyticOnNhd ℂ γ (ball 0 r)) (m : ∀ t ∈ ball (0:ℂ) r, γ t ∈ D) :
    Trail.Panel (fun t ↦ P (γ t)) (fun t ↦ W ∩ P (γ t) ⁻¹' T) (fun _ ↦ T) 0 r := by
  have b (t) (i : t ∈ ball (0:ℂ) r) (z) (v : z ∈ W) :
      AnalyticAt ℂ (fun y : ℂ × ℂ ↦ P (γ y.1) y.2) (t,z) :=
    (d.joint _ (m _ i) _ (subset_closure v)).comp_of_eq
      (((o t i).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  refine ⟨l,fun t i ↦ d.fiber _ (m t i),?_,fun t i z v ↦ b _ i _ v.1,?_⟩
  · intro t i z v
    exact (continuousAt_snd.eventually (d.buffer.eventually_mem v.1)).and
      ((b _ i _ v.1).continuousAt.eventually
        ((d.fiber _ (m _ i)).open_target.eventually_mem v.2))
  obtain ⟨C,h⟩ := d.compact.isBounded.exists_norm_le
  exact ⟨max C 0,le_max_right _ _,fun _ _ _ i ↦
    (h _ (subset_closure i.1)).trans (le_max_left _ _)⟩

public lemma axes (l : ∀ γ : ℂ → ℂ × ℂ, γ 0 = p → AnalyticAt ℂ γ 0 →
    AnalyticAt ℂ (fun t ↦ F (γ t).1 (γ t).2) 0) : LevelLine.Axes F p := by
  have x := l (fun t ↦ (t+p.1,p.2)) (by simp)
    ((analyticAt_id.add analyticAt_const).prod analyticAt_const)
  have y := l (fun t ↦ (p.1,t+p.2)) (by simp)
    (analyticAt_const.prod (analyticAt_id.add analyticAt_const))
  constructor
  · have d : AnalyticAt ℂ (fun t ↦ t-p.1) p.1 := analyticAt_id.sub analyticAt_const
    exact (x.comp_of_eq d (sub_self _)).congr (Eventually.of_forall fun t ↦ by simp)
  have d : AnalyticAt ℂ (fun t ↦ t-p.2) p.2 := analyticAt_id.sub analyticAt_const
  exact (y.comp_of_eq d (sub_self _)).congr (Eventually.of_forall fun t ↦ by simp)

end HybridDisk
end
end MandelbrotArea.Periods.Parapuzzle
