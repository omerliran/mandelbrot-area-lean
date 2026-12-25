module

public import MandelbrotArea.MovingGermCritical
public import MandelbrotArea.SurgerySubchart
public import MandelbrotArea.DiskIndexRemove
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
/-!
# Dividing a perturbation by a marked double zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- Division by the marked double zero is uniformly bounded, including
at the zero itself. -/
public lemma divide (p : 0 < B) (d : AnalyticOnNhd ℂ f (ball 0 B))
    (q : deriv f 0 = 0) (b : ∀ z ∈ ball 0 B, ‖f z‖ ≤ δ) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 B) ∧
      (∀ z, z^2 * Q z = f z - f 0) ∧
      ∀ z ∈ ball 0 B, ‖Q z‖ ≤ 2 * δ / B / B := by
  let D := dslope f 0
  have j := mem_ball_self (x:= (0:ℂ)) p
  have e : D 0 = 0 := (dslope_same f 0).trans q
  have a : AnalyticOnNhd ℂ D (ball 0 B) := fun _ m ↦ (d _ m).dslope
  refine ⟨dslope D 0,fun _ m ↦ (a _ m).dslope,?_,?_⟩
  · intro z
    have h := sub_smul_dslope D 0 z
    simp only [sub_zero,smul_eq_mul,e] at h
    rw [sq,mul_assoc,h]
    simpa [D] using sub_smul_dslope f 0 z
  have c : MapsTo f (ball 0 B) (closedBall (f 0) (2*δ)) := by
    intro z m
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [b z m,b 0 j])
  intro y i
  refine Complex.norm_dslope_le_div_of_mapsTo_ball a.differentiableOn ?_ i
  intro z m
  rw [e,mem_closedBall_zero_iff]
  exact Complex.norm_dslope_le_div_of_mapsTo_ball d.differentiableOn c m

/-- Use the local inverse with value one, without a global branch choice. -/
public lemma root_at_one (p : 0 < ε) :
    ∃ (h : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ ∀ u : ℂ, ‖u‖ < δ →
      AnalyticAt ℂ h (1+u) ∧ (h (1+u))^2 = 1+u ∧ ‖h (1+u) - 1‖ < ε := by
  let f := fun z : ℂ ↦ z^2
  have a : AnalyticAt ℂ f 1 := analyticAt_id.fun_pow 2
  have b : deriv f 1 ≠ 0 := by simp [f]
  obtain ⟨h,d,e,t⟩ : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧ h 1 = 1 ∧
      ∀ᶠ y in 𝓝 1, (h y)^2 = y := by
    have v : ∃ h : ℂ → ℂ, AnalyticAt ℂ h (f 1) ∧ h (f 1) = 1 ∧
        ∀ᶠ y in 𝓝 (f 1), f (h y) = y :=
      ⟨_,a.analyticAt_localInverse b,(a.hasStrictDerivAt.eventually_left_inverse b).self_of_nhds,
        a.hasStrictDerivAt.eventually_right_inverse b⟩
    simpa only [f,one_pow] using v
  have v : ∀ᶠ y in 𝓝 (1:ℂ), h y ∈ ball 1 ε :=
    d.continuousAt.eventually (by rw [e];exact ball_mem_nhds _ p)
  obtain ⟨δ,l,k⟩ := Metric.mem_nhds_iff.mp (d.eventually_analyticAt.and (t.and v))
  refine ⟨h,δ,l,fun u m ↦ ?_⟩
  obtain ⟨a,b,c⟩ := k (show 1+u ∈ ball (1:ℂ) δ from by simpa [mem_ball,dist_eq_norm])
  exact ⟨a,b,by simpa [mem_ball,dist_eq_norm] using c⟩

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
