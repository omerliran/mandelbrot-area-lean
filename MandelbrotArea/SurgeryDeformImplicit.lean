module

public import MandelbrotArea.SurgeryVariationUnique
public import MandelbrotArea.PerturbBlock
public import MandelbrotArea.InverseChart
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
# An analytic local section at fixed cycle data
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
/-- Local analytic solution of a two-equation system at fixed right hand side. -/
public theorem vary (v : AnalyticAt ℂ D (0,c,x))
    (p : Bijective (fderiv ℂ (fun y ↦ D (0,y)) (c,x))) :
    ∃ Z : ℂ → ℂ × ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = (c,x) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), D (t,Z t) = D (0,c,x)) ∧
      ∀ᶠ q in 𝓝 ((0:ℂ),c,x), D q = D (0,c,x) → q.2 = Z q.1 := by
  let S := fun z : ℂ × ℂ × ℂ ↦ (z.1,D z)
  have s : AnalyticAt ℂ S (0,c,x) := analyticAt_fst.prod v
  have i := (Perturbation.block v p).injective
  obtain ⟨g,h,a,b,d⟩ := NeutralCycle.invert s rfl (fun z e ↦ i (e.trans (map_zero _).symm))
  let L := fun t : ℂ ↦ (t,D (0,c,x))
  have u : AnalyticAt ℂ L 0 := analyticAt_id.prod analyticAt_const
  have y : g (L 0) = (0,c,x) := a
  refine ⟨fun t ↦ (g (L t)).2,analyticAt_snd.comp (h.comp_of_eq u rfl),congrArg Prod.snd y,?_,?_⟩
  · filter_upwards [u.continuousAt.eventually d] with t l
    have q : (g (L t)).1 = t := congrArg Prod.fst l
    exact (congrArg D (Prod.ext q.symm rfl : (t,(g (L t)).2) = _)).trans (congrArg Prod.snd l)
  filter_upwards [b] with z l
  intro e
  have q : S z = L z.1 := Prod.ext rfl e
  rw [q] at l
  exact congrArg Prod.snd l.symm
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
