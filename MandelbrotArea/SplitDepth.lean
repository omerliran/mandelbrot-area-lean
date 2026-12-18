module

public import MandelbrotArea.SplitWeights
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A lower bound at the central encounter and a scale jump at a rim encounter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {f : ℂ → ℂ} {S : Set ℂ}

variable {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


public lemma Visit.slope_floor (a : Visit c R τ i f g v)
    (s : InfiniteReturns c) (p : 0 < R) (l : ‖v‖ ≤ 1/2) :
    1 ≤ 524288 * R * ‖dyn c i‖ := by
  have b := a.chart.no_sink s p a.here
  have e := a.chart.critical_slope a.inside a.here
  have k := (Univalent.reverse_growth a.chart.target.ana a.chart.target.inj a.rim).2
  have y : ‖deriv g v‖ ≤ 8388608 * R^2 := by
    linarith only [b,mul_le_mul_of_nonneg_right l a.source_pos.le]
  have t : 16 * R ≤ ‖deriv f v‖ := by
    linarith only [a.depth,k,mul_le_mul_of_nonneg_right l (norm_nonneg (deriv f 0))]
  apply le_of_mul_le_mul_left _ p
  linarith only [t,e,mul_le_mul_of_nonneg_left y (norm_nonneg (dyn c i))]

public lemma Visit.after_floor (a : Visit c R τ i f g v)
    (s : InfiniteReturns c) (p : 0 < R) (l : ‖v‖ ≤ 1/2) (b : R/4 ≤ ‖critical i c‖) :
    1/1048576 ≤ ‖dyn c (i+1)‖ := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  linarith only [a.slope_floor s p l,mul_le_mul_of_nonneg_right b (norm_nonneg (dyn c i))]

public lemma Visit.outer_scale (a : Visit c R τ i f g v) (l : 1/2 ≤ ‖v‖) :
    32*R ≤ ‖critical i c‖ := by
  have y := Univalent.lower a.chart.target.ana a.chart.target.inj a.rim
  rw [a.chart.base,sub_zero,← a.chart.critical_value a.inside a.here] at y
  linarith only [a.depth,y,mul_le_mul_of_nonneg_right l (norm_nonneg (deriv f 0))]


variable {w : ℝ}
variable (a : Controlled c i f g v R (1/16) σ α C w)
    (s : InfiniteReturns c) (o : n = i+(j+1)) (d : R = 2*‖critical n c‖)
    (x₀ : (quad c)^[n-i] c ∈ g '' ball 0 (1/64))

namespace Controlled
include a s o d x₀

public lemma separate (b : R/4 ≤ ‖critical i c‖) :
    1/1048576 ≤ ‖dyn c (i+1)‖ ∨
      64 * ‖critical n c‖ ≤ ‖critical i c‖ ∧
        24 * ‖critical n c‖^2 * ‖dyn c (j+1)‖ ≤ ‖critical j c‖^2 * ‖dyn c (n+1)‖ := by
  rcases le_total ‖v‖ (1/2) with l|l
  · have p := norm_pos_iff.mpr (s.no_center n)
    exact Or.inl (a.toVisit.after_floor s (by rw [d]; positivity) l b)
  exact Or.inr ⟨by linarith only [d,a.toVisit.outer_scale l],a.rim_slope o d x₀ l⟩

end Controlled

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
