module

public import MandelbrotArea.RadialSumAccessLifts
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coherent changes of angle across every inverse step
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

/-- A single logarithmic displacement works for all inverse
iterates along any connected access. -/
public theorem common_logs (o : IsOpen S) (e : 0 < n)
    (a : ∀ i, ContinuousOn (Y i) S)
    (b : ∀ i, ∀ z ∈ S, Y i z ≠ 0)
    (h : ∀ i, ∀ z ∈ S, Y i z ^ (n^i) = Y 0 z)
    (u : IsPreconnected U) (v : U ⊆ S) (p : x ∈ U) (q : y ∈ U) :
    ∃ A : ℂ, ∀ i, Y i y = Y i x * Complex.exp (A/(n:ℂ)^i) := by
  apply u.induction₂ (fun x y ↦ ∃ A : ℂ, ∀ i, Y i y = Y i x * Complex.exp (A/(n:ℂ)^i))
    (fun _ l ↦ (local_logs o e a b h (v l)).filter_mono nhdsWithin_le_nhds) _ _ p q
  · rintro x y z _ _ _ ⟨A,r⟩ ⟨B,t⟩
    exact ⟨A+B,fun i ↦ by rw [t i,r i,add_div,Complex.exp_add,mul_assoc]⟩
  · rintro x y _ _ ⟨A,r⟩
    exact ⟨-A,fun i ↦ by rw [r i,neg_div,Complex.exp_neg,mul_assoc,
      mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one]⟩

end Access

end
end MandelbrotArea.Periods.Renorm
