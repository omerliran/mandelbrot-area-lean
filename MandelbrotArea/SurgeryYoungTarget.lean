module

public import MandelbrotArea.SurgeryYoungNearest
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

/-!
# Two terminal alternatives and existence at every low record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

public structure Target (c : ℂ) (n : ℕ) (R L B : ℝ) : Prop where
  unit_pos : 0 < R
  radius : 0 < L
  terminal : R*‖dyn c n‖ ≤ ‖critical n c‖
  exit : (L*‖deriv (critical n) c‖ = 4*‖critical n c‖ ∧ ‖dyn c (n+1)‖ ≤ B) ∨
    (L*‖deriv (critical n) c‖ ≤ 4*‖critical n c‖ ∧ 2*proximity c n ≤ L ∧
      ‖dyn c (n+1)‖ ≤ B*‖dyn c (residue c n)‖)

public theorem target (s : InfiniteReturns c) (w : Low c B (n+1)) :
    ∃ L, Target c n (‖critical n c‖/‖dyn c n‖) L B ∧ L ≤ 2*proximity c n := by
  have a := norm_pos_iff.mpr (s.no_center n)
  have d := norm_pos_iff.mpr (s.nonzero n)
  have p := proximity_pos s.exceptional_mem.2 n
  have H := (div_mul_cancel₀ ‖critical n c‖ d.ne').le
  by_cases h : 4*‖critical n c‖ ≤ (2*proximity c n)*‖deriv (critical n) c‖
  · have u : 0 < ‖deriv (critical n) c‖ := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) h) (by positivity)
    exact ⟨_,⟨div_pos a d,div_pos (by positivity) u,H,
      Or.inl ⟨div_mul_cancel₀ _ u.ne',w.bounded⟩⟩,(div_le_iff₀ u).mpr h⟩
  exact ⟨_,⟨div_pos a d,mul_pos two_pos p,H,
    Or.inr ⟨(lt_of_not_ge h).le,le_rfl,w _ (Nat.le_succ_of_le (residue_le c n))⟩⟩,le_rfl⟩

public theorem Target.window (H : Target c n R L B) (T : Tube c n R L ρ)
    (s : InfiniteReturns c) (b : 1 ≤ B) :
    ∃ V, Shadow.Window c V (n+1) L (12*B/ρ) := by
  rcases H.exit with ⟨x,y⟩|⟨x,y,e⟩
  · exact T.window s H.radius b H.terminal x y
  exact T.nearest s H.radius b H.terminal x y e
end Young

end
end MandelbrotArea.Periods.Surgery
