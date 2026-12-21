module

public import MandelbrotArea.SurgeryCopiesHybrid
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
# Pointwise coverage from shrinking straightening copies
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

open Renorm

@[expose] public def Shrinking (c : ℂ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ ε > 0, ∃ (n : ℕ) (H : ℂ ≃ₜ ℂ),
    Approx k H ∧ c ∈ H '' ball (0:ℂ) (5/2) ∧ diam (H '' ball (0:ℂ) 3) < ε ∧
    ∀ w ∈ ball (0:ℂ) (1/4), Straightens (H w) n w

public theorem Shrinking.cluster (s : Shrinking c) : Cluster c := by
  obtain ⟨k,p,q,b⟩ := s
  refine ⟨ratio k,fun ε e ↦ ?_⟩
  obtain ⟨n,H,w,a,h,l⟩ := b ε e
  exact ⟨H,w.limit p q,mark a l,(mark a l).near h⟩

public theorem Shrinking.ample (s : Shrinking c) (e : InfiniteReturns c) : Ample c :=
  s.cluster.ample (fun ⟨i,h⟩ ↦ e.no_center i h)

public theorem Shrinking.null :
    volume {c : ℂ | c ∈ exceptional ∧ Shrinking c} = 0 := by
  apply measure_mono_null _ ample_null
  rintro c ⟨e,s⟩
  exact ⟨e.1,s.cluster.ample (fun a ↦ e.2 (centers_subset a))⟩
end Copies
end
end MandelbrotArea.Periods.Surgery
