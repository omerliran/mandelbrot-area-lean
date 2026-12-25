module

public import MandelbrotArea.SeamLiftProduct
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
# Vertical derivatives on the compact gluing collar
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

/-- Joint C² regularity and parameter analyticity of the vertical first jet. -/
@[expose] public def Jet (P : ℂ × ℂ → ℂ → ℂ) (p : ℂ × ℂ) (x : ℂ) : Prop :=
  ContDiffAt ℝ 2 (uncurry P) (p,x) ∧ AnalyticAt ℂ (fun t ↦ P t x) p ∧
    ∀ v, AnalyticAt ℂ (fun t ↦ fderiv ℝ (P t) x v) p

public lemma Jet.cont (h : Jet P p x) :
    ContinuousAt (fun y : (ℂ × ℂ) × ℂ ↦ fderiv ℝ (P y.1) y.2) (p,x) := by
  let F := fun y : (ℂ × ℂ) × ℂ ↦ P y.1
  have m : ContDiffAt ℝ 2 (uncurry F) ((p,x),x) :=
    h.1.comp (f:=fun y : ((ℂ × ℂ) × ℂ) × ℂ ↦ (y.1.1,y.2)) ((p,x),x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (m.fderiv (m:=0) (g:=Prod.snd) contDiffAt_snd (by norm_num)).continuousAt

public lemma zero (h : ∀ᶠ z in 𝓝 x, ∀ t, P t z = 0) :
    Jet P p x ∧ fderiv ℝ (P p) x = 0 := by
  have k (t) : P t =ᶠ[𝓝 x] fun _ ↦ 0 := h.mono fun _ i ↦ i t
  have m (t) : fderiv ℝ (P t) x = 0 := by rw [(k t).fderiv_eq];simp
  refine ⟨⟨?_,?_,?_⟩,m p⟩
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually h] with y i
    exact i y.1
  · simp only [h.self_of_nhds]
    exact analyticAt_const
  intro v
  simp only [m,zero_apply]
  exact analyticAt_const

public lemma small (h : ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (p,x), Jet P y.1 y.2)
    (e : ∀ z, P p z = 0) (u : 0 < ε) :
    ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (p,x), Jet P y.1 y.2 ∧
      ‖P y.1 y.2‖ < ε ∧ ‖fderiv ℝ (P y.1) y.2‖ < ε := by
  have a : Jet P p x := h.self_of_nhds
  have m : fderiv ℝ (P p) x = 0 := by rw [show P p = fun _ ↦ 0 from funext e];simp
  exact h.and ((a.1.continuousAt.norm.tendsto.eventually_lt_const
    (by simpa [uncurry,e] using u)).and
    (a.cont.norm.tendsto.eventually_lt_const (by simpa [m] using u)))

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
