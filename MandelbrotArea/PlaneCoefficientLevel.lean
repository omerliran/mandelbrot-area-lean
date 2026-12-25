module

public import MandelbrotArea.PlaneCoefficientEscape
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
/-!
# Rigidity of holomorphic disks of bounded conjugacies
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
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
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere
/-- A normalized conjugacy preserves the parameter potential, including
on the escaping side. No assumption about Julia set area is needed. -/
public lemma preserves (e : ∀ z, Y₀ (quad a z) = quad b (Y₀ z))
    (j : Y₀ 0 = 0) (d : ∀ z, ‖Y₀ z - z‖ ≤ B) :
    paramPotential a = paramPotential b := by
  have h : Semiconj Y₀ (quad a) (quad b) := e
  have y : Y₀ a = b := by simpa only [quad,j,zero_pow (by decide : 2 ≠ 0),zero_add] using e 0
  have w (n : ℕ) : ‖point b b n - point a a n‖ ≤ B := by
    have u := h.iterate_right n a
    rw [y] at u
    simpa only [point,u] using d (point a a n)
  exact le_antisymm (compare w) (compare fun n ↦ by rw [norm_sub_rev];exact w n)

/-- An open piece of a potential level can occur only inside M. -/
public lemma flat {b₀ : ℝ} (h : ∀ᶠ z in 𝓝 a, paramPotential z = b₀) : a ∈ interior M := by
  rw [mem_interior_iff_mem_nhds,M_eq_multibrot]
  by_cases j : b₀ = 1
  · filter_upwards [h] with z l
    exact potential_eq_one.mp (l.trans j)
  have k : ∀ᶠ z in 𝓝 a, z ∈ (multibrot 2)ᶜ :=
    h.mono fun z u m ↦ j (u.symm.trans (potential_eq_one.mpr m))
  rcases (bottcher_analytic _ k.self_of_nhds).eventually_constant_or_nhds_le_map_nhds with w|w
  · have m : ∀ᶠ z in 𝓝 a, z = a := (k.and w).mono fun _ i ↦
      bottcher_inj' i.1 k.self_of_nhds i.2
    have r : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
    exact False.elim ((r.and
      (m.filter_mono nhdsWithin_le_nhds)).exists.elim fun z l ↦ l.1 l.2)
  have m : sphere (0:ℂ) b₀ ∈ 𝓝 (bottcher' 2 a) := by
    apply w
    rw [mem_map]
    filter_upwards [h] with z l
    change dist (bottcher' 2 z) 0 = b₀
    rw [dist_zero_right,← bottcher_coe,norm_bottcher]
    exact l
  have y := mem_interior_iff_mem_nhds.mpr m
  rw [interior_sphere'] at y
  exact False.elim y

public theorem constant (u : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (e : ∀ z ∈ ball (0:ℂ) R, paramPotential (f z) = paramPotential c)
    (m : x ∈ ball (0:ℂ) R) (n : y ∈ ball (0:ℂ) R)
    (d : f x ∉ interior M) : f y = f x := by
  rcases (u _ m).eventually_constant_or_nhds_le_map_nhds with h|h
  · exact u.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ ↦ f x) analyticOnNhd_const
      (convex_ball _ _).isPreconnected m h n
  apply False.elim
  apply d
  apply flat (b₀:=paramPotential c)
  apply h
  rw [mem_map]
  filter_upwards [isOpen_ball.mem_nhds m] with z l
  exact e z l

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
