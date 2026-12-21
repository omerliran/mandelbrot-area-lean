module

public import MandelbrotArea.SurgerySlidingTrack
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
# Replacing any initial segment without increasing the later errors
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
namespace Obstruction.Sliding
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma limited_splice (c : ℂ) (h : Limited a) (k : ℕ) : Limited (splice c a k) := by
  obtain ⟨R,g,b⟩ := h
  refine ⟨max R (∑ j ∈ Finset.range k, ‖track c j‖),g.trans (le_max_left _ _),fun i ↦ ?_⟩
  rw [splice]
  split
  next l => exact (Finset.single_le_sum (f:=fun j ↦ ‖track c j‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr l)).trans (le_max_right _ _)
  exact (b i).trans (le_max_left _ _)

public lemma before (c : ℂ) (a : ℕ → ℂ) (v : n < k) : defect c (splice c a k) n = 0 := by
  induction n with
  | zero => simp [defect,splice,v,track]
  | succ n ih =>
    have w := Nat.lt_of_succ_lt v
    rw [defect,ih w,miss]
    simp only [splice,ite_eq_left w,ite_eq_left v,track,sub_self,norm_zero,zero_mul,add_zero]

public theorem later (s : InfiniteReturns c) (a : ℕ → ℂ) (v : k ≤ n) :
    defect c (splice c a k) n ≤ defect c a n := by
  induction n, v using Nat.le_induction with
  | base =>
    cases k with
    | zero => simp [splice,defect]
    | succ k =>
      rw [defect,before c a (Nat.lt_succ_self k),zero_add,miss]
      simp only [splice,ite_eq_left (Nat.lt_succ_self k),ite_eq_right (lt_irrefl _)]
      simpa only [track] using track_error s a (k+1)
  | succ n l ih =>
    rw [defect,defect]
    apply add_le_add ih
    simp only [miss,splice,ite_eq_right (not_lt.mpr l),
      ite_eq_right (not_lt.mpr (Nat.le_succ_of_le l)),le_refl]
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
