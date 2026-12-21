module

public import MandelbrotArea.SurgeryRotationRise
public import MandelbrotArea.RadialSumChebyshevProduct
public import MandelbrotArea.PowerBudget
public import MandelbrotArea.RadialSumChebyshevAngular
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
# Absolute control when periods divisible by a level period are omitted
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Attachment

open RadialSum RadialSum.TracePair.Chebyshev

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def fee (c : ℂ) (q n p : ℕ) : ℝ :=
  if q ∣ p then 0 else ‖RadialSum.TracePair.Chebyshev.cell c 1 n p‖ / (n:ℝ)

public lemma fee_nn (c : ℂ) (q n p : ℕ) : 0 ≤ fee c q n p := by
  unfold fee
  split <;> positivity

public theorem fees (c : ℂ) (q n : ℕ) :
    HasSum (fee c q n) (discarded c q n / n) := by
  have A (p) (e : p ∉ n.divisors) : fee c q n p = 0 := by simp [fee,RadialSum.TracePair.Chebyshev.cell,e]
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (f:=fee c q n) (s:=n.divisors) A using 1
  rw [discarded,Finset.sum_div,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p e
  simp [fee,RadialSum.TracePair.Chebyshev.cell,e,ite_not]

public theorem total_fee (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (uncurry (fee c q)) := by
  apply (summable_prod_of_nonneg (fun _ ↦ fee_nn _ _ _ _)).mpr
  refine ⟨fun n ↦ (fees c q n).summable,?_⟩
  change Summable (fun n ↦ ∑' p, fee c q n p)
  simp_rw [(fees c q _).tsum_eq]
  exact discarded_summable s v
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
