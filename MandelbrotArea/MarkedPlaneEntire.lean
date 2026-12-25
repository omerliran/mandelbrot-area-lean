module

public import MandelbrotArea.SeamLiftInitial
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
/-!
# Recovering a centered quadratic from its normalized exterior conjugacy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Normalize
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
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
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}

public lemma escape (c : ℂ) :
    Tendsto (quad c) (cocompact ℂ) (cocompact ℂ) := by
  have u : Tendsto (fun z : ℂ ↦ z^2) (cocompact ℂ) (cocompact ℂ) := by
    rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_pow]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop
  exact (show Tendsto (Homeomorph.addRight c) (cocompact ℂ) (cocompact ℂ) from
    (Homeomorph.addRight c).map_cocompact.le).comp u

/-- A normalized conjugacy with a quadratic germ at infinity forces
the exact monic centered polynomial. No coefficient-growth estimate
away from infinity is needed. -/
public theorem entire (d : Differentiable ℂ f)
    (h : Tendsto (fun z ↦ Φ z - z) (cocompact ℂ) (𝓝 0))
    (e : ∀ᶠ z in cocompact ℂ, f (Φ z) = Φ (quad c z)) :
    f = quad (f 0) := by
  let g := fun x : ℂ ↦ f x - x^2
  have a : Differentiable ℂ (dslope g 0) := by
    intro x
    exact ((show AnalyticAt ℂ g x from
      (d.analyticAt x).fun_sub (analyticAt_id.fun_pow 2)).dslope).differentiableAt
  have b : Tendsto (fun z ↦ (Φ z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have k : Tendsto (Φ : ℂ → ℂ) (cocompact ℂ) (cobounded ℂ) := by
      rw [cobounded_eq_cocompact]
      exact Φ.map_cocompact.le
    exact tendsto_inv₀_cobounded.comp k
  have r : ∀ᶠ z in cocompact ℂ, Φ z ≠ 0 :=
    (show Tendsto (Φ : ℂ → ℂ) (cocompact ℂ) (cocompact ℂ)
      from Φ.map_cocompact.le).eventually (isCompact_singleton (x:=(0:ℂ))).compl_mem_cocompact
  have t : Tendsto (dslope g 0) (cocompact ℂ) (𝓝 0) := by
    rw [← Φ.map_cocompact,tendsto_map'_iff]
    have y := (((h.comp (escape c)).add (tendsto_const_nhds (x:=c-g 0))).mul b).sub
      (h.mul ((tendsto_const_nhds (x:=(2:ℂ))).sub (h.mul b)))
    simp only [mul_zero,zero_mul,sub_zero] at y
    apply y.congr'
    filter_upwards [e,r] with z i j
    have k := sub_smul_dslope g 0 (Φ z)
    simp only [sub_zero,smul_eq_mul,g,i,comp_apply,quad] at k ⊢
    rw [← mul_right_inj' j, k]
    field_simp
    ring
  funext z
  have i := sub_smul_dslope g 0 z
  rw [a.apply_eq_of_tendsto_cocompact z t,smul_zero,eq_comm,sub_eq_zero] at i
  simpa [g,quad,sub_eq_iff_eq_add,add_comm] using i

end Normalize
end
end MandelbrotArea.Periods.Parapuzzle
