module

public import MandelbrotArea.SeamLiftNearest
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
# A differentiable cutoff for the gluing collar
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

/-- A cutoff for a compact seam, equal to one near the seam and zero
near every point outside the prescribed collar. -/
public lemma cutoff (k : IsCompact S) (o : IsOpen U) (i : S ⊆ U) :
    ∃ ρ : ℂ → ℂ, ContDiff ℝ 2 ρ ∧ (∀ z ∈ S, ρ =ᶠ[𝓝 z] 1) ∧
      ∀ z ∉ U, ρ =ᶠ[𝓝 z] 0 := by
  apply k.induction_on (p:=fun T ↦ ∃ ρ : ℂ → ℂ, ContDiff ℝ 2 ρ ∧
    (∀ z ∈ T, ρ =ᶠ[𝓝 z] 1) ∧ ∀ z ∉ U, ρ =ᶠ[𝓝 z] 0)
  · exact ⟨0,contDiff_const,fun _ h ↦ h.elim,fun _ _ ↦ EventuallyEq.rfl⟩
  · rintro _ _ a ⟨ρ,d,l,h⟩
    exact ⟨ρ,d,fun _ m ↦ l _ (a m),h⟩
  · rintro _ _ ⟨ρ,d,l,h⟩ ⟨σ,e,v,j⟩
    refine ⟨fun z ↦ 1-(1-ρ z)*(1-σ z),
      contDiff_const.sub ((contDiff_const.sub d).mul (contDiff_const.sub e)),?_,?_⟩
    · rintro z (m|m)
      · filter_upwards [l _ m] with x y
        simp [y]
      filter_upwards [v _ m] with x y
      simp [y]
    intro z m
    filter_upwards [h _ m,j _ m] with x t b
    simp [t,b]
  intro x m
  obtain ⟨R,p,t⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (i m))
  let f : ContDiffBump x := ⟨R/4,R/2,by positivity,by linarith⟩
  refine ⟨ball x f.rIn,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ f.rIn_pos),
    Complex.ofRealCLM ∘ f,Complex.ofRealCLM.contDiff.comp (f.contDiff (n:=2)),?_,?_⟩
  · intro z i
    filter_upwards [f.eventuallyEq_one_of_mem_ball i] with z w
    simp [w]
  intro z n
  have b : z ∉ tsupport f := by
    rw [f.tsupport_eq]
    exact mt (fun h ↦ t (closedBall_subset_ball
      (by change R/2 < R;linarith) h)) n
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp b] with y v
  simp [v]

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
