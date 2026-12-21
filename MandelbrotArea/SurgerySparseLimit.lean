module

public import MandelbrotArea.SurgerySparseEliminate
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
# Compactness of bounded families of truncated derivative trajectories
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


/-- The compactness obstruction works for approximate trajectories whose
relations hold eventually at each fixed index. -/
public theorem bounded_paths (g : InfiniteReturns c) (X B : ℕ → ℤ → ℂ)
    (l : ∀ i t, X i t ∈ orbitSet c) (p : ∀ i, B i 0 = 1)
    (F : ∀ t, ∀ᶠ i in atTop, X i (t+1) = quad c (X i t) ∧
      B i t = 2*X i t*B i (t+1))
    (h : ∀ i (J : Finset ℤ), ∑ t ∈ J, ‖B i t‖ ≤ A) : False := by
  let D := fun (i : ℕ) (t : ℤ) ↦ (X i t,B i t)
  have k : IsCompact {v : ℤ → ℂ × ℂ | ∀ t, v t ∈ orbitSet c ×ˢ closedBall 0 A} :=
    isCompact_pi_infinite fun _ ↦ (orbitSet_compact g).prod (isCompact_closedBall _ _)
  have Y (i t) : D i t ∈ orbitSet c ×ˢ closedBall 0 A :=
    ⟨l i t,mem_closedBall_zero_iff.mpr (by simpa [D] using h i {t})⟩
  obtain ⟨v,V,σ,K,j⟩ := k.tendsto_subseq (x:=D) Y
  have U (t : ℤ) : Tendsto (fun i ↦ X (σ i) t) atTop (𝓝 (v t).1) :=
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp j t)
  have W (t : ℤ) : Tendsto (fun i ↦ B (σ i) t) atTop (𝓝 (v t).2) :=
    (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp j t)
  have L (t) := K.tendsto_atTop.eventually (F t)
  refine Bilateral.elim (u:=fun t ↦ (v t).1) (b:=fun t ↦ (v t).2)
    ⟨fun t ↦ (V t).1,?_,?_,?_,?_⟩ g
  · exact fun t ↦ tendsto_nhds_unique_of_eventuallyEq (U (t+1))
      (((U t).pow 2).add tendsto_const_nhds) ((L t).mono fun _ y ↦ y.1)
  · exact fun t ↦ tendsto_nhds_unique_of_eventuallyEq (W t)
      ((tendsto_const_nhds.mul (U t)).mul (W (t+1))) ((L t).mono fun _ y ↦ y.2)
  · exact tendsto_nhds_unique_of_eventuallyEq (W 0) tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ p _)
  apply Summable.of_norm
  apply summable_of_sum_le (c:=A) (fun _ ↦ norm_nonneg _)
  exact fun J ↦ le_of_tendsto (tendsto_finsetSum J fun t _ ↦ (W t).norm)
    (Eventually.of_forall fun i ↦ h (σ i) J)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
