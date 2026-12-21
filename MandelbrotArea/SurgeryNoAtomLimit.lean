module

public import MandelbrotArea.SurgeryNoAtomWindow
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
# A bounded sequence with all forward convolution tests zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


/-- A bilateral summable kernel annihilates a nonzero bounded
sequence on one whole half-line. -/
public theorem annihilator (h : Summable b) :
    ∃ a : ℤ → ℂ, (∃ t, a t ≠ 0) ∧ (∀ t, ‖a t‖ ≤ 1) ∧
      ∀ n, test b a n = 0 := by
  choose A p q r using window h
  have k : IsCompact {v : ℤ → ℂ | ∀ t, v t ∈ closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _
  obtain ⟨v,bv,σ,l,g⟩ := k.tendsto_subseq
    (x:=A) (fun d t ↦ mem_closedBall_zero_iff.mpr (q d t))
  have G := tendsto_pi_nhds.mp g
  have E : v 0 = 1 := tendsto_nhds_unique_of_eventuallyEq (G 0)
    tendsto_const_nhds (Eventually.of_forall fun n ↦ p _)
  have F (i : ℕ) : Tendsto (fun n ↦ test b (A (σ n)) i) atTop (𝓝 (test b v i)) := by
    unfold test
    refine tendsto_tsum_of_dominated_convergence h.norm
      (fun t ↦ tendsto_const_nhds.mul (G _)) (Eventually.of_forall fun n t ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (q _ _)
  have D : ∃ j : ℕ, ∀ i > j, test b v i = 0 := by
    by_cases o : ∀ i, test b v i = 0
    · exact ⟨0,fun i _ ↦ o i⟩
    push Not at o
    obtain ⟨j,y⟩ := o
    refine ⟨j,fun i t ↦ ?_⟩
    apply tendsto_nhds_unique_of_eventuallyEq (F i) tendsto_const_nhds
    filter_upwards [(F j).eventually_ne y,l.tendsto_atTop.eventually
      (eventually_ge_atTop i)] with m u w
    exact (r _ j i t w).resolve_left u
  obtain ⟨j,w⟩ := D
  refine ⟨fun t ↦ v (t+(j:ℤ)+1),⟨-(j:ℤ)-1,?_⟩,
    fun t ↦ mem_closedBall_zero_iff.mp (bv _),fun n ↦ ?_⟩
  · dsimp only
    rw [show -(j:ℤ)-1+j+1=0 by omega,E]
    exact one_ne_zero
  simpa only [test,Nat.cast_add,Nat.cast_one,add_assoc] using w (n+j+1) (by omega)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
