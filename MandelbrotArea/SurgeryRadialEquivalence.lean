module

public import MandelbrotArea.SurgeryRadialMark
public import MandelbrotArea.SurgeryRadialNearby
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
# An exact description of the uniform marking condition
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

public theorem cluster_iff (p : c ∉ centers) :
    Cluster c ↔ ∃ B : ℝ, 0 < B ∧ {V : ↑components | score c V ≤ B}.Infinite := by
  refine ⟨fun h ↦ h.infinite p,?_⟩
  rintro ⟨B,b,h⟩
  obtain ⟨m,t⟩ := pow_unbounded_of_one_lt B (show (1:ℝ) < 16^2 by norm_num)
  rw [pow_right_comm] at t
  refine ⟨2*m+1,fun ε v ↦ ?_⟩
  obtain ⟨V,y,d⟩ := scores_near b h v
  obtain ⟨H,a,u,e⟩ := realize p V m (y.trans t.le)
  exact ⟨H,a,u,e.symm ▸ d⟩

public theorem escape (p : c ∉ centers) :
    ¬ Cluster c ↔ Tendsto (score c) cofinite atTop := by
  rw [cluster_iff p]
  constructor
  · intro h
    apply Filter.tendsto_atTop.mpr
    intro B
    have a : {V : ↑components | score c V ≤ max B 1}.Finite :=
      not_infinite.mp fun e ↦ h ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),e⟩
    exact Eventually.mono (show ∀ᶠ V in cofinite, ¬ score c V ≤ max B 1 from
      by simpa only [eventually_iff,mem_cofinite,compl_ofPred,not_not] using a) fun V v ↦
      (le_max_left _ _).trans (lt_of_not_ge v).le
  rintro h ⟨B,_,e⟩
  obtain ⟨V,a,u⟩ := (e.frequently_cofinite.and_eventually (h.eventually
    (eventually_gt_atTop B))).exists
  exact u.not_ge a
end Copies
end
end MandelbrotArea.Periods.Surgery
