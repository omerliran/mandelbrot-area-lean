module

public import MandelbrotArea.SurgeryRotationParseval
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
# The logarithmic mean as a signed sum over periods off the multiples
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def off (c : ℂ) (q i : ℕ) : ℂ :=
  if q ∣ i then 0 else trace i c / i

@[expose] public def realTrace (c : ℂ) (q : ℕ) := (∑' i, off c q i).re

public lemma off_sum (s : InfiniteReturns c) (v : Level c q U V) : Summable (off c q) := by
  apply Summable.of_norm
  simpa only [off,apply_ite norm,norm_zero,norm_div,Complex.norm_natCast] using off_multiples s v

public lemma one_change (p : 0 < q) (b : IsPrimitiveRoot t q) (c : ℂ) (i : ℕ) :
    (∑ k ∈ Finset.range q, change c (t^k) i) = -(q:ℂ) * off c q i := by
  have F := root_square b (Nat.mod_lt i p) p
  rw [show t^(i%q) = t^i by rw [b.eq_orderOf,pow_mod_orderOf]] at F
  simp only [pow_zero,map_one,mul_one] at F
  have E (k : ℕ) : change c (t^k) i = ((t^i)^k-1)*(trace i c/i) := by
    simp only [change,rotationTerm,one_pow,one_mul,mul_one,pow_right_comm t k i]
    ring
  simp_rw [E]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,F,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,off]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split <;> ring

public lemma all_changes (s : InfiniteReturns c) (v : Level c q U V) (b : IsPrimitiveRoot t q) :
    (∑ k ∈ Finset.range q, (∑' i, change c (t^k) i).re) = -(q:ℝ) * realTrace c q := by
  have F (k : ℕ) (_ : k ∈ Finset.range q) : Summable (change c (t^k)) := by
    refine change_sum s v ?_ ?_
    · rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
    rw [pow_right_comm,b.pow_eq_one,one_pow]
  have g := (Summable.tsum_finsetSum (f:=fun k ↦ change c (t^k)) F).symm
  have W := congrArg Complex.re g
  simp_rw [one_change v.pos b c,tsum_mul_left] at W
  simpa [realTrace,Complex.re_sum] using W
end Phase

end
end MandelbrotArea.Periods.Susceptibility
