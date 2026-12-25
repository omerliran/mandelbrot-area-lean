module

public import MandelbrotArea.SparsePoleNear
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
# Separating the interpolation nodes from both sets of poles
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

/-- Visits among the first n positive iterates of zero at squared scale R. -/
@[expose] public def close (c : ℂ) (n : ℕ) (R : ℝ) : Finset ℕ :=
  (range n).filter fun j ↦ ‖critical j c‖^2 ≤ R

public lemma mem_close : j ∈ close c n R ↔ j < n ∧ ‖critical j c‖^2 ≤ R := by
  simp [close]

public lemma location (c : ℂ) (j : ℕ) :
    dist (critical (j+1) c) c = ‖critical j c‖^2 := by
  rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
    ← critical_eq]

/-- All the noninitial poles are either close to c or beyond the frame. -/
@[expose] public def Clear (c : ℂ) (n k : ℕ) (r : ℝ) :=
  ∀ j < n, 2*(k:ℝ)*‖critical j c‖^2 ≤ r ∨ 6*(k:ℝ)^3*r ≤ ‖critical j c‖^2

public lemma dist_law (h : Frame c k r v) (p : 0 < k)
    (q : Clear c n k r) (w : i ∈ Rings.indices k) (l : j < n+1) :
    v i ≠ critical j c := by
  cases j with
  | zero => exact dist_pos.mp (h.pos.trans_le (radius h w).1)
  | succ j =>
    rcases q j (Nat.lt_of_succ_lt_succ l) with e|e
    · rw [← location] at e
      exact (close_factor h p w e).1
    intro a
    rw [← location,← a] at e
    have d := h.pos
    linarith only [e,(radius h w).2,show 0 < (k:ℝ)^3*r by positivity]

public lemma far_product (h : Frame c k r v) (t : 6*(k:ℝ)^3*r ≤ ‖critical j c‖^2) :
    ‖Rings.product (Rings.indices k) v c (critical (j+1) c)‖ ≤ (1/2:ℝ)^k := by
  have e : (Rings.indices k).card = k := by simp [Rings.indices]
  refine (Rings.product_small ?_).trans (by rw [e])
  intro i g
  rw [location]
  linarith only [(radius h g).2,t]

public lemma small_scale (h : Frame c k r v) (p : 0 < k)
    (g : j ∈ close c n (r/(2*(k:ℝ)))) :
    ‖Rings.product (Rings.indices k) v c (critical (j+1) c)‖ ≤ 2 := by
  apply close_product h p
  rw [location]
  exact (le_div_iff₀' (by positivity)).mp (mem_close.mp g).2
end SparsePole
end
end MandelbrotArea.Periods
