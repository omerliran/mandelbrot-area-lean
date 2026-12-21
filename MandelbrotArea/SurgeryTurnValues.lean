module

public import MandelbrotArea.SurgeryTurnStrict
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
# The value of a correction on each periodic label
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

open Obstruction

public theorem value_periodic (s : InfiniteReturns c) (e : 0 < δ) (h : Witness c δ N S)
    {L : Dual} (b : Realizes c N S L)
    (v : Level c q U V) (p : IsPrimitiveRoot t q) (a : ℕ → ℂ) :
    L (fun i ↦ a (i%q)) = ∑ j ∈ Finset.range q, a j * profile c t q j := by
  have z : (fun i ↦ a (i%q)) = ∑ j ∈ Finset.range q, a j • fiber q j 1 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fiber,Pi.one_apply,
      mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt i v.pos))]
  rw [z,map_sum]
  refine Finset.sum_congr rfl fun j w ↦ ?_
  rw [map_smul,masses s e h b v p (Finset.mem_range.mp w),smul_eq_mul]

@[expose] public def correction (z : ℂ) := if z=0 then 1 else direction z

public lemma correction_unit (z : ℂ) : ‖correction z‖=1 := by
  rw [correction]
  split
  · exact norm_one
  next h =>
    rw [direction,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

public lemma correct (z : ℂ) : correction z * z = (‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h]
  rw [correction,ite_eq_right h,direction_eq]
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
