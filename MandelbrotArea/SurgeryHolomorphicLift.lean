module

public import MandelbrotArea.SurgeryHolomorphicAbsolute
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
# Eliminating moving arguments by an explicit bounded correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open ExteriorKernel
namespace HolomorphicTests
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The sequence obtained by eliminating the moving arguments. -/
@[expose] public def project (c : ℂ) (φ : ℕ → ℂ → ℂ) (i : ℕ) :=
  ∑' n, row c (φ (i+n)) n 0

@[expose] public def tail (c : ℂ) (φ : ℕ → ℂ → ℂ) (i : ℕ) :=
  ∑' n : ℕ, row c (φ (i+(n+1))) (n+1) i

public lemma sum_rows (s : c ∈ M) (h : Family φ B) (i j : ℕ) :
    Summable (fun n ↦ row c (φ (i+n)) n j) :=
  (weighted s (h.change (fun n ↦ i+n)) j).of_norm

public lemma omit_zero {a : ℕ → ℂ} {B : ℝ}
    (h : Summable (fun n ↦ ‖a n‖)) (l : (∑' n, ‖a n‖) ≤ B) :
    ‖∑' n : ℕ, a (n+1)‖ ≤ B := by
  rw [h.tsum_eq_zero_add] at l
  have m : Summable (fun n ↦ ‖a (n+1)‖) := (summable_nat_add_iff 1).mpr h
  exact (norm_tsum_le_tsum_norm m).trans
    ((le_add_of_nonneg_left (norm_nonneg (a 0))).trans l)

public lemma tail_bound (s : c ∈ M) (h : Family φ B) (i : ℕ) :
    ‖tail c φ i‖ ≤ 35840 * B := by
  let u := h.change (fun n ↦ i+n)
  exact omit_zero (a:=fun n ↦ row c (φ (i+n)) n i) (weighted s u i) (finite s u i)

public theorem reduction (s : c ∈ M) (h : Family φ B) (i : ℕ) :
    φ i (critical i c) + tail c φ i =
      project c φ i + Obstruction.transfer c (tail c φ) i := by
  have g := sum_rows s h i i
  have j : (∑' n, row c (φ (i+n)) n i) =
      φ i (critical i c) + tail c φ i := by
    rw [g.tsum_eq_zero_add,Nat.add_zero,row_zero]
    rfl
  rw [← j]
  cases i with
  | zero => rw [Obstruction.transfer,add_zero]; rfl
  | succ i =>
    rw [Obstruction.transfer,← sub_eq_iff_eq_add',project,
      ← g.tsum_sub (sum_rows s h _ 0),tail,← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [relation,show i+1+n=i+(n+1) by omega]
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
