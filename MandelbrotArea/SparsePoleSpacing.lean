module

public import MandelbrotArea.SparsePoleVisits
public import MandelbrotArea.SurgeryRootFloorPrefixCharge
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting very close returns by partitioning the time interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

open Surgery.RootFloor Rescaling.Span
variable {D W : ℝ} {h N : ℕ}

public lemma separate (s : c ∉ attracting) (v : 0 < h)
    (u : ∀ j < h, ∀ z, (quad c)^[j] z = 0 → 9*scaleCost*R < dist z c)
    (a : i ∈ close c n R) (d : j ∈ close c n R) (l : i < j) :
    i/h < j/h := by
  have f : i+h ≤ j := by
    by_contra! w
    let r := max ‖critical i c‖ ‖critical j c‖
    have e : r^2 ≤ R := by
      unfold r
      rcases le_total ‖critical i c‖ ‖critical j c‖ with y|y
      · rw [max_eq_right y]
        exact (mem_close.mp d).2
      rw [max_eq_left y]
      exact (mem_close.mp a).2
    obtain ⟨z,⟨k,g,t⟩,b⟩ := between_visits s l (le_max_left _ _) (le_max_right _ _)
    exact (u _ (by omega : k < h) z t).not_ge (b.trans (mul_le_mul_of_nonneg_left e
      (mul_nonneg (by norm_num) (zero_le_one.trans scale_one))))
  apply (Nat.le_div_iff_mul_le v).mpr
  rw [Nat.succ_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self i h) h).trans f

public theorem count (s : c ∉ attracting) (v : 0 < h) (l : n ≤ b*h)
    (u : ∀ j < h, ∀ z, (quad c)^[j] z = 0 → 9*scaleCost*R < dist z c) :
    (close c n R).card ≤ b := by
  have f : MapsTo (fun j ↦ j/h) (↑(close c n R)) (↑(range b)) := by
    intro i a
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul v).mpr ((mem_close.mp a).1.trans_le l))
  have g : InjOn (fun j ↦ j/h) (↑(close c n R)) := by
    intro i a j d x
    rcases lt_trichotomy i j with t|t|t
    · exact ((separate s v u a d t).ne x).elim
    · exact t
    exact ((separate s v u d a t).ne x.symm).elim
  exact (Finset.card_le_card_of_injOn _ f g).trans_eq (Finset.card_range _)
end SparsePole
end
end MandelbrotArea.Periods
