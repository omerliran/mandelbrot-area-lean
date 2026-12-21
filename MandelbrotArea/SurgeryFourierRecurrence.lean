module

public import MandelbrotArea.SurgeryFourierDisks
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
# The cyclic recurrence for weighted positions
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


namespace Spectrum
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma cycle (h : t^q=1) (f : ℕ → ℂ) (j : ℕ) :
    extract t q (j+q) f = extract t q j f := by
  unfold extract
  simp_rw [pow_add,pow_right_comm t _ q,h,one_pow,mul_one]

public lemma weighted_identity (c : ℂ) (b : ‖z‖=1) (j : ℕ) :
    2*(2*c*response c z/(2-z)*conj (z^(j+1))) -
      2*c*response c z/(2-z)*conj (z^j) =
      2*c*(response c z*conj (z^(j+1))) := by
  have E : z * conj (z^(j+1)) = conj (z^j) := by
    rw [pow_succ',map_mul,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      b,one_pow,Complex.ofReal_one,one_mul]
  rw [← E]
  have y := off_two b
  field_simp

/-- A cyclic linear system computes the first moments from the masses alone. -/
public theorem recurrence (c : ℂ) (p : IsPrimitiveRoot t q) (h : 0 < q) (j : ℕ) :
    2*location c t q (j+1) - location c t q j = 2*c*profile c t q (j+1) := by
  unfold location profile extract
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ weighted_identity c
    (show ‖t^k‖=1 by rw [norm_pow,p.norm'_eq_one h.ne',one_pow]) j
end Spectrum
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
