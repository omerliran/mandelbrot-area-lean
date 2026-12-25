module

public import MandelbrotArea.SparsePoleToll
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
# Eliminating the preimage test using a sum over the initial orbit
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

public lemma depth_radius (s : c ∉ attracting) (q : 1 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (2*C*(1+expansion c 0 h))*R = 1 ∧
      ∀ j < h, ∀ z, (quad c)^[j] z = 0 → C*R < dist z c := by
  let E := expansion c 0 h
  have e : 0 ≤ E := expansion_nonneg c 0 h
  let R := (2*C*(1+E))⁻¹
  have u : 1 ≤ 2*C*(1+E) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) q) (le_add_of_nonneg_right e)
  have w : 0 < R := inv_pos.mpr (zero_lt_one.trans_le u)
  have y : 2*C*(1+E)*R = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le u).ne'
  refine ⟨R,w,inv_le_one_of_one_le₀ u,y,?_⟩
  intro j l z g
  by_contra! b
  have t : 1 ≤ C*R*E := prefix_charge s g l b
  linarith only [y,t,mul_pos (zero_lt_one.trans_le q) w]

/-- A finite alternative. The only orbit sum uses the first h iterates. -/
public theorem short (p : 0 < b) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n h : ℕ},
      InfiniteReturns c → 0 < n → 0 < h → n ≤ b*h →
      ‖dyn c n‖ ≤ C*(1+expansion c 0 h)*toll b n * (‖deriv (critical n) c‖+1) ∨
      (∃ H : ↑components, h < period H ∧ period H ≤ n ∧ score c H ≤ D) := by
  obtain ⟨C,D,q,d,F⟩ := window p
  refine ⟨2*C,D,by linarith,d,?_⟩
  intro c n h s a v l
  obtain ⟨R,r,o,w,g⟩ := depth_radius (h:=h) s.exceptional_mem.2 q
  rcases F s a v l r o g with f|f
  · left
    have t := mul_le_mul_of_nonneg_left f
      (mul_nonneg (show 0 ≤ 2*C by linarith) (add_nonneg zero_le_one (expansion_nonneg c 0 h)))
    rwa [← mul_assoc _ R,w,one_mul,← mul_assoc _ (toll b n)] at t
  exact Or.inr f
end SparsePole
end
end MandelbrotArea.Periods
