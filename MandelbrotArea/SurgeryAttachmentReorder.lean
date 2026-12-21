module

public import MandelbrotArea.SurgeryAttachmentPieces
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
# Exchange the index and the exact period in the rotated trace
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


public theorem by_index (h : Repelling c) (t : ℂ) (n : ℕ) :
    HasSum (piece c t n) (change c t n) := by
  have A := ((cell_sum c 1 n).div_const (n:ℂ)).mul_left (t^n-1)
  simp_rw [show piece c t n = fun p ↦ (t^n-1) * (RadialSum.TracePair.Chebyshev.cell c 1 n p/n) from funext (piece_eq _ _ _)]
  convert A using 1
  cases n with
  | zero => simp [change,rotationTerm]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n),power_one h,change,rotationTerm,one_pow,mul_one]
    ring

public theorem by_period (h : Repelling c) (l : ‖t‖ = 1) (p : ℕ) :
    HasSum (fun n ↦ piece c t n p) (primitive p c 1 - primitive p c (t^p)) := by
  simpa only [piece,grouped,Finset.sum_range_one,turn,pow_zero,mul_one,one_pow]
    using (grouped_period (z:=1) h Nat.one_pos (by simp) p).sub
      (grouped_period h Nat.one_pos l.le p)

public theorem reorder (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) :
    HasSum (fun p ↦ primitive p c 1 - primitive p c (t^p)) (∑' i, change c t i) := by
  have a := absolute_piece s v b h
  have l := a.hasSum.prod_fiberwise (by_index (repelling s) t)
  have g := a.prod_symm.hasSum.prod_fiberwise (by_period (repelling s) b)
  rw [l.tsum_eq,← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) _]
  exact g
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
