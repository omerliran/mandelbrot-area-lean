module

public import MandelbrotArea.SurgeryAttachmentRoots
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
# A period-grouped distance formula for the signed trace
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


@[expose] public def mean (c t : ℂ) (q p : ℕ) :=
  (∑ k ∈ Finset.range q, row c (t^k) p) / q

/-- A level's real trace is the period-grouped mean of differences
of log distances to attachments and to roots. -/
public theorem mean_series (s : InfiniteReturns c) (v : Level c q U V)
    (b : IsPrimitiveRoot t q) :
    HasSum (mean c t q) (realTrace c q) := by
  have g (k : ℕ) (_ : k ∈ Finset.range q) :
      HasSum (row c (t^k)) (-(∑' i, change c (t^k) i).re) := by
    refine gap_series s v ?_ ?_
    · rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
    rw [pow_right_comm,b.pow_eq_one,one_pow]
  have a := (hasSum_sum g).div_const (q:ℝ)
  rw [Finset.sum_neg_distrib,all_changes s v b,neg_mul,neg_neg,
    mul_div_cancel_left₀ _ (by exact_mod_cast v.pos.ne')] at a
  exact a

public theorem empty (b : t^q = 1) (e : q ∣ p) (c : ℂ) : mean c t q p = 0 := by
  obtain ⟨l,rfl⟩ := e
  have h (k : ℕ) : (t^k)^(q*l) = 1 := by
    rw [pow_right_comm,pow_mul t q l,b,one_pow,one_pow]
  simp [mean,row,h,gap]
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
