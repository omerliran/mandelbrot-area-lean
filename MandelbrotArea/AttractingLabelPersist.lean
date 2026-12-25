module

public import MandelbrotArea.AttractingLabelTrap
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
# Analytic continuation of the multiplier in the return family
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Sink
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam
variable {P : ℂ × ℂ → ℂ → ℂ} {D : Set (ℂ × ℂ)} {p q : ℂ × ℂ} {H : ℂ ≃ₜ ℂ}
  {W : Set ℂ} {k : ℕ} {μ : ℂ} {u₀ : ↑centers}
/-- Continuation in the original family, before it is known how the
straightening varies with the parameters. -/
public theorem persist (d : Region P D W T) (m : q ∈ D) (i : x ∈ filled (P q) W)
    (p : 0 < n) (e : (P q)^[n] x = x) (j : ‖deriv ((P q)^[n]) x‖ < 1) :
    ∃ b : ℂ × ℂ → ℂ, AnalyticAt ℂ b q ∧ ‖b q‖ < 1 ∧
      ∀ᶠ t in 𝓝 q, ∃ z ∈ interior (filled (P t) W),
        (P t)^[n] z = z ∧ HasDerivAt ((P t)^[n]) (b t) z ∧ ‖b t‖ < 1 := by
  let F := fun y : (ℂ × ℂ) × ℂ ↦ (P y.1)^[n] y.2
  let A := fun t z ↦ (P t)^[n] z - z
  have v : AnalyticAt ℂ F (q,x) := steps d m i n
  have g : AnalyticAt ℂ (uncurry A) (q,x) := v.sub analyticAt_snd
  have o : AnalyticAt ℂ ((P q)^[n]) x :=
    v.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have l : deriv (A q) x ≠ 0 := by
    have t := (o.differentiableAt.hasDerivAt.sub (hasDerivAt_id' x)).deriv
    rw [show deriv (A q) x = _ from t]
    apply sub_ne_zero.mpr
    intro a
    rw [a,norm_one] at j
    exact lt_irrefl _ j
  obtain ⟨G,_,_,_,y,k,h,_⟩ := local_lift g l
  let z := fun t ↦ G (t,x)
  let Q := fun t ↦ (t,z t)
  have t : AnalyticAt ℂ Q q := analyticAt_id.prod
    (y.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have a : Q q = (q,x) := Prod.ext rfl k
  let L := ContinuousLinearMap.apply ℂ ℂ (((0:ℂ × ℂ),1) : (ℂ × ℂ) × ℂ)
  let b := fun t ↦ fderiv ℂ F (Q t) (0,1)
  have f : AnalyticAt ℂ b q := (L.analyticAt _).comp (v.fderiv.comp_of_eq t a)
  have u (t) (g : AnalyticAt ℂ F (Q t)) : HasDerivAt ((P t)^[n]) (b t) (z t) :=
    g.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl
  have w : ‖b q‖ < 1 := by
    have u₀ := u q (by rwa [a])
    rw [← u₀.deriv,show z q = x from k]
    exact j
  have H : Tendsto Q (𝓝 q) (𝓝 (q,x)) := a ▸ t.continuousAt.tendsto
  have B : Tendsto (fun t ↦ (t,x)) (𝓝 q) (𝓝 (q,x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨b,f,w,?_⟩
  filter_upwards [H.eventually v.eventually_analyticAt,B.eventually h,
    H.eventually (stages d m i n).eventually_nhds,f.continuousAt.norm.eventually (gt_mem_nhds w)]
    with s r h₁ y₁ y₂
  have e₀ : (P s)^[n] (z s) = z s := sub_eq_zero.mp
    (h₁.trans (show A q x = 0 from sub_eq_zero.mpr e))
  refine ⟨z s,trap p e₀ (u s r) y₂ ?_,e₀,u s r,y₂⟩
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually y₁

end Sink
end
end MandelbrotArea.Periods.Parapuzzle
