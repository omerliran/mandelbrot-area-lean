module

public import MandelbrotArea.RadialSumAccessStraight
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
# Periodic rays at repelling periodic points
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

public lemma periodic_body (s : c ∈ M) (u : 0 < m) (e : point c p m = p) :
    p ∈ body c := by
  apply (body_iff s).mpr
  apply power_real (Nat.one_lt_pow u.ne' (by decide : (1:ℕ) < 2)) (value_pos _ _)
  rw [← value_iter,e]

/-- A repelling periodic point of a connected quadratic Julia set is
the landing point of a periodic external ray. No local connectivity
assumption is needed. -/
public theorem landing (s : c ∈ M) (u : 0 < m)
    (e : point c p m = p) (a : 1 < ‖mulAt c p m‖) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∃ i : ℕ, 0 < i ∧ w ^ (2^(m*i):ℕ) = w) ∧
      Tendsto (path c w) (𝓝[>] 0) (𝓝 p) := by
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt 2 a
  have j : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at b)
  have w : point c p (m*k) = p := by
    rw [point,iterate_mul]
    exact iterate_fixed e _
  have d : 2 < ‖mulAt c p (m*k)‖ := by rwa [NeutralCycle.weight_pow e,norm_pow]
  obtain ⟨R,g,C⟩ := chart_at w d
  have P := periodic_body s u e
  obtain ⟨h,f,z,B,r,l,o,Q⟩ := arrive s C (Nat.mul_pos u j) P (boundary e a)
  exact ⟨z,r,⟨k*h,Nat.mul_pos j f,by rwa [← Nat.mul_assoc]⟩,
    straight s (Nat.one_lt_pow (Nat.mul_pos (Nat.mul_pos u j) f).ne' (by decide)) r P o Q⟩

end Access

end
end MandelbrotArea.Periods.Renorm
