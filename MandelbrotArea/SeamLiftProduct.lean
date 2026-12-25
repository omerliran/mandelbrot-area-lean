module

public import MandelbrotArea.SeamLiftCutoff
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
/-!
# A holomorphic family of vertical real derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}

/-- A smooth dynamical cutoff without parameter dependence. -/
@[expose] public def taper (ρ : ℂ → ℂ) (B₀ : (ℂ × ℂ) × ℂ → ℂ)
    (p : ℂ × ℂ) (x : ℂ) := ρ x * B₀ (p,x)

/-- The vertical real derivative of a joint holomorphic function is
obtained by evaluation of its complex derivative. -/
public lemma vertical (h : AnalyticAt ℂ B₀ (p,x)) (v : ℂ) :
    fderiv ℝ (fun z ↦ B₀ (p,z)) x v = fderiv ℂ B₀ (p,x) (0,v) := by
  have a := (hasFDerivAt_const (𝕜:=ℂ) p x).prodMk (hasFDerivAt_id (𝕜:=ℂ) (x:=x))
  have b := (h.differentiableAt.hasFDerivAt.comp (f:=fun z ↦ (p,id z)) x a).restrictScalars ℝ
  exact DFunLike.congr_fun b.fderiv v

public lemma product (h : AnalyticAt ℂ B₀ (p,x)) (d : DifferentiableAt ℝ ρ x) (v : ℂ) :
    fderiv ℝ (taper ρ B₀ p) x v = ρ x * fderiv ℂ B₀ (p,x) (0,v) +
      B₀ (p,x) * fderiv ℝ ρ x v := by
  have a : AnalyticAt ℂ (fun z ↦ B₀ (p,z)) x :=
    h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have b := d.hasFDerivAt.mul (a.differentiableAt.restrictScalars ℝ).hasFDerivAt
  rw [← vertical h]
  exact DFunLike.congr_fun b.fderiv v

/-- The real cutoff changes the vertical derivative in both directions,
while preserving holomorphic dependence on the two parameters. -/
public lemma parameter (h : AnalyticAt ℂ B₀ (p,x)) (d : ContDiff ℝ 2 ρ) :
    ContDiffAt ℝ 2 (uncurry (taper ρ B₀)) (p,x) ∧
      AnalyticAt ℂ (fun t ↦ taper ρ B₀ t x) p ∧
      ∀ v, AnalyticAt ℂ (fun t ↦ fderiv ℝ (taper ρ B₀ t) x v) p := by
  have a : AnalyticAt ℂ (fun t ↦ (t,x)) p := analyticAt_id.prod analyticAt_const
  have b := h.comp_of_eq a rfl
  refine ⟨(d.contDiffAt.comp _ contDiffAt_snd).mul
    (h.contDiffAt.restrict_scalars ℝ),analyticAt_const.fun_mul b,?_⟩
  intro v
  let L := ContinuousLinearMap.apply ℂ ℂ ((0,v) : (ℂ × ℂ) × ℂ)
  have m : AnalyticAt ℂ (fun t ↦ ρ x * fderiv ℂ B₀ (t,x) (0,v) +
      B₀ (t,x) * fderiv ℝ ρ x v) p :=
    (analyticAt_const.fun_mul ((L.analyticAt _).comp (h.fderiv.comp_of_eq a rfl))).fun_add
      (b.fun_mul analyticAt_const)
  apply m.congr
  filter_upwards [a.continuousAt.eventually h.eventually_analyticAt] with t i
  exact (product i (d.differentiable (by norm_num) x) v).symm

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
