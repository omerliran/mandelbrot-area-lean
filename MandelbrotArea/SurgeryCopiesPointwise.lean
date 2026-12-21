module

public import MandelbrotArea.SurgeryCopiesCluster
public import MandelbrotArea.InfiniteReturns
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

/-!
# Using only forward convergence at individual points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

/-- A pointwise limit with a common bound on the Beltrami coefficient.
The approximants need only be smooth in the given disk. -/
@[expose] public def Approx (k : ℝ) (H : ℂ ≃ₜ ℂ) :=
  ∃ h : ℕ → ℂ ≃ₜ ℂ,
    (∀ i, ContDiffOn ℝ 1 (h i : ℂ → ℂ) (ball (0:ℂ) 4) ∧
      ∀ z ∈ ball (0:ℂ) 4, ‖db (fderiv ℝ (h i) z)‖ ≤ k*‖dz (fderiv ℝ (h i) z)‖) ∧
    ∀ z ∈ ball (0:ℂ) 4, Tendsto (fun i ↦ h i z) atTop (𝓝 (H z))

public lemma Approx.limit (u : Approx k H) (p : 0 ≤ k) (q : k < 1) :
    Limit (ratio k) H := by
  obtain ⟨h,g,v⟩ := u
  exact ⟨h,fun i ↦ ⟨(ratio_pos p q).le,(g i).1,fun z e ↦ dilatation q ((g i).2 z e)⟩,v⟩

public lemma pointwise {g : ℕ → ℂ ≃ₜ ℂ}
    (a : ∀ S : Set ℂ, IsCompact S → S ⊆ ball 0 4 → ∀ ε > 0,
      ∃ N : ℕ, ∀ i ≥ N, ∀ z ∈ S, ‖g i z - H z‖ < ε)
    (z : ℂ) (h : z ∈ ball 0 4) : Tendsto (fun i ↦ g i z) atTop (𝓝 (H z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨N,t⟩ := a {z} isCompact_singleton (singleton_subset_iff.mpr h) ε p
  exact (eventually_ge_atTop N).mono fun i v ↦ by
    rw [dist_eq_norm]
    exact t _ v z rfl
end Copies
end
end MandelbrotArea.Periods.Surgery
