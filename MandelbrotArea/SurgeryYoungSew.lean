module

public import MandelbrotArea.SurgeryYoungLocal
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
/-!
# A discrete Young estimate on every small interval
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

/-- A discrete sewing estimate. Control of the states at the right endpoint
is deliberately omitted, so that the estimate can be used for induction. -/
public theorem sew (U : Gauge J n τ) (F : Field A₁ J n η) (h : Euler A₁ Z n)
    (p : 0 ≤ M) (s : 0 ≤ C) (r : 2*τ^2*C+4 ≤ C)
    (a : i ≤ j) (b : j ≤ n) (v : C*J i j ≤ 1)
    (w : ∀ l, i ≤ l → l < j → ‖Z l‖ ≤ 1 ∧ ‖Z l‖+η ≤ M) :
    Local A₁ J Z i j C M := by
  induction D : j-i using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    have q := U.nonneg i j a b
    rcases a.eq_or_lt with e|e
    · subst j
      simp only [Local,rest,inc,sub_self,norm_zero]
      constructor <;> positivity
    obtain ⟨k,t,x,l,m⟩ := U.split _ _ e b
    obtain ⟨z,y⟩ := w i le_rfl e
    have short (i₀ j₀ : ℕ) (c₀ : i ≤ i₀) (c₁ : i₀ ≤ j₀) (c₂ : j₀ ≤ j)
        (c₃ : j₀-i₀ < d) : Local A₁ J Z i₀ j₀ C M :=
      ih _ c₃ c₁ (c₂.trans b) ((mul_le_mul_of_nonneg_left
        (U.mono _ _ _ _ c₀ c₁ c₂ b) s).trans v)
        (fun _ d₁ d₂ ↦ w _ (c₀.trans d₁) (d₂.trans_le c₂)) rfl
    obtain ⟨g,o⟩ := short i k le_rfl t x.le (by omega)
    have P := (short (k+1) j (by omega) x le_rfl (by omega)).1
    have B := compare U F p t (Nat.le_succ k) x b (w k t x).1 z o
    have A : ‖inc A₁ (k+1) j (Z (k+1))-inc A₁ (k+1) j (Z i)‖ ≤ 2*M*J i j^2 := by
      rcases (show k+1 ≤ j from x).eq_or_lt with f|f
      · rw [f,inc,inc,sub_self,sub_self,sub_self,norm_zero]
        positivity
      have A₀ : i ≤ k+1 := by omega
      exact compare U F p A₀ f.le le_rfl b (w _ A₀ f).1 z
        (short i (k+1) le_rfl A₀ f.le (by omega)).2
    apply finish F e.le b q v p z y
    rw [identity h (x.trans_le b)]
    refine assemble p r (g.trans ?_) (P.trans ?_) B A
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (U.nonneg _ _ t (x.le.trans b)) l 2) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (U.nonneg _ _ x b) m 2) (by positivity)
end Young

end
end MandelbrotArea.Periods.Surgery
