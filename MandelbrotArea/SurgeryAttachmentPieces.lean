module

public import MandelbrotArea.SurgeryAttachmentFee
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
# Changing the angle before summing by exact period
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


@[expose] public def piece (c t : ℂ) (n p : ℕ) :=
  logEntry c 1 1 n p - logEntry c t 1 n p

public lemma piece_eq (c t : ℂ) (n p : ℕ) :
    piece c t n p = (t^n - 1) * (RadialSum.TracePair.Chebyshev.cell c 1 n p / n) := by
  simp only [piece,logEntry,one_pow,one_mul]
  ring

public theorem piece_le (b : ‖t‖ = 1) (h : t^q = 1) (c : ℂ) (n p : ℕ) :
    ‖piece c t n p‖ ≤ 2 * fee c q n p := by
  rw [piece_eq]
  by_cases e : q ∣ p
  · suffices (t^n-1) * (RadialSum.TracePair.Chebyshev.cell c 1 n p / n) = 0 by
      rw [this,norm_zero]; exact mul_nonneg (by norm_num) (fee_nn _ _ _ _)
    by_cases l : p ∈ n.divisors
    · obtain ⟨d,rfl⟩ := e.trans (Nat.dvd_of_mem_divisors l)
      rw [pow_mul,h,one_pow,sub_self,zero_mul]
    simp [RadialSum.TracePair.Chebyshev.cell,l]
  rw [norm_mul,norm_div,Complex.norm_natCast,fee,ite_eq_right e]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_pow,b,one_pow,norm_one]
  norm_num

public theorem absolute_piece (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) : Summable (uncurry (piece c t)) :=
  Summable.of_norm_bounded ((total_fee s v).mul_left 2)
    (fun l ↦ piece_le b h c l.1 l.2)
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
