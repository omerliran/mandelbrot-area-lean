module

public import MandelbrotArea.SurgeryDeformImplicit
public import MandelbrotArea.SurgeryDeformWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A genuine holomorphic continuation at constant multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
namespace KernelModulus
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {a₀ x₀ y₀ u v y₁ z₁ : ℂ} {α₀ β₀ : ℂ → ℂ}
  {D : ℂ × ℂ × ℂ → ℂ × ℂ}
/-- A parameter and a phase point varying holomorphically while the
multiplier remains constant. -/
public theorem curve (h : DiffContOnCl ℂ f (ball 0 5))
    (a : Attracts c x (n+1)) (e : ExactMark c x (n+1)) :
    ∃ α β : ℂ → ℂ, AnalyticAt ℂ α 0 ∧ AnalyticAt ℂ β 0 ∧ α 0 = c ∧ β 0 = x ∧
      (∀ᶠ t in 𝓝 (0:ℂ), packet c f t (α t) (β t) (n+1) = (β t,mulAt c x (n+1))) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt ((changeMap c f t (α t))^[n+1])
        (mulAt c x (n+1)) (β t) := by
  have b := interior_subset (Surgery.Hybrid.basin a)
  have y := analytic_packet c f x h b (n+1)
  have w : AnalyticAt ℂ (blockMap c f n) (0,c,x) :=
    ((analyticAt_fst.comp y).sub (analyticAt_snd.comp analyticAt_snd)).prod (analyticAt_snd.comp y)
  obtain ⟨Z,i,t,k,_⟩ := vary w (by rw [start]; exact marked_regular a e)
  have u : Tendsto (fun t ↦ (t,Z t)) (𝓝 0) (𝓝 ((0:ℂ),c,x)) := by
    rw [← t]
    exact tendsto_id.prodMk_nhds i.continuousAt
  have m : ∀ᶠ t in 𝓝 (0:ℂ), packet c f t (Z t).1 (Z t).2 (n+1) =
      ((Z t).2,mulAt c x (n+1)) := by
    filter_upwards [k] with t j
    simp only [blockMap,origin_phase,origin_weight,e.1,sub_self,Prod.mk.injEq,sub_eq_zero] at j
    exact Prod.ext j.1 j.2
  refine ⟨_,_,analyticAt_fst.comp i,analyticAt_snd.comp i,congrArg Prod.fst t,
    congrArg Prod.snd t,m,?_⟩
  filter_upwards [m,u.eventually (packet_weight h b (n+1))] with t v l
  rw [← show (packet c f t (Z t).1 (Z t).2 (n+1)).2 = mulAt c x (n+1) by rw [v]]
  exact l
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
