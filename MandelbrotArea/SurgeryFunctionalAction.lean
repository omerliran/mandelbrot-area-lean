module

public import MandelbrotArea.SurgeryFunctionalSpace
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
# Finite masked functionals with a common bound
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
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

@[expose] public def action (c : ℂ) (F : Finset (ℕ × ℕ)) (n : ℕ) (a : ℕ → ℂ) :=
  (∑ i ∈ Finset.range (n+1), mask c F i * (dyn c i)⁻¹ * a i) / shifted c F 0

public lemma action_add (c : ℂ) (F : Finset (ℕ × ℕ)) (n : ℕ) (a b : ℕ → ℂ) :
    action c F n (a+b) = action c F n a + action c F n b := by
  simp only [action,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]

public lemma action_smul (c : ℂ) (F : Finset (ℕ × ℕ)) (n : ℕ) (z : ℂ) (a : ℕ → ℂ) :
    action c F n (z • a) = z * action c F n a := by
  simp only [action,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

public lemma action_bound (e : 0 < δ) (h : Witness c δ N S)
    (w : costSum c a (N n) ≤ R * Renorm.weights c (N n)) (b : 0 ≤ R) :
    ‖action c (S n) (N n) a‖ ≤ R/δ := by
  rw [action,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (nonzero e h n)) e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.big n).le b)
  rw [mul_left_comm R δ,mul_comm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_trans ?_ w)) e.le
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,norm_inv,mul_comm _ ‖a i‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (mask_le c (h.separate n) _)) (norm_nonneg _)
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
