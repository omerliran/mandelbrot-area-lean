module

public import MandelbrotArea.RadialSumAccessMarking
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
# Uniform landing along an analytic family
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

public lemma Family.path_analytic (D : Family m f g F) (a : x ∈ ball (0:ℂ) 1) (b : ‖w‖ = 1)
    (e : 0 < t) : AnalyticAt ℂ (fun z ↦ path (f z) w t) x :=
  (Parapuzzle.path_analyticAt_param (c:=f x) b (by
    rw [critical_height (D.connected x a)]
    exact Real.exp_lt_one_iff.mpr (by linarith))).comp (D.parameter _ a)

public lemma Family.path_ne (D : Family m f g F) (a : x ∈ ball (0:ℂ) 1) (b : ‖w‖ = 1)
    (e : 0 < t) : path (f x) w t ≠ g x :=
  avoid (D.connected _ a) (D.body_mem a) (by
    rw [path_value (D.connected _ a) b e]
    exact Real.exp_lt_one_iff.mpr (by linarith))

/-- Uniform landing at the marked periodic point on compact subdisks. -/
public theorem Family.motion (D : Family m f g F) (b : ‖w‖ = 1)
    (k : Tendsto (path (f 0) w) (𝓝[>] 0) (𝓝 (g 0)))
    (q : 0 ≤ r) (v : r < 1) :
    TendstoUniformlyOn (fun t z ↦ path (f z) w t) g (𝓝[>] 0) (closedBall 0 r) := by
  obtain ⟨A,l⟩ := uniform_bound (Real.exp_pos (-1))
  rw [show closedBall (0:ℂ) r = closedBall 0 (r*1) by rw [mul_one]]
  apply uniform_disk zero_lt_one q v (A+2) _ k
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t h
  refine ⟨fun x a ↦ (D.path_analytic a b h.1).sub (D.marked x a),fun x a ↦
    ⟨D.path_ne a b h.1,?_⟩⟩
  have j : Real.exp (-1) ≤ value (f x) (path (f x) w t) := by
    rw [path_value (D.connected x a) b h.1,Real.exp_le_exp]
    exact neg_le_neg h.2
  exact lt_of_le_of_lt (dist_le_norm_add_norm _ _)
    (add_lt_add_of_lt_of_le (l (D.connected _ a) j) (D.body_mem a 0))

end Access

end
end MandelbrotArea.Periods.Renorm
