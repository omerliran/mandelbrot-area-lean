module

public import MandelbrotArea.RadialSumAccessLanding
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
# A full cycle of distinct landing rays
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

/-- One cyclic orbit of pairwise distinct external angles. -/
public structure Angles (m h : ℕ) (W : ℕ → ℂ) : Prop where
  pos : 0 < h
  unit : ∀ i, ‖W i‖ = 1
  step : ∀ i, W (i+1) = W i ^ (2^m:ℕ)
  last : W h = W 0
  distinct : InjOn W (Iio h)

public lemma angle_power (w : ℂ) (m i : ℕ) :
    (fun z : ℂ ↦ z^(2^m:ℕ))^[i] w = w^(2^(m*i):ℕ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply',ih,Nat.mul_succ,pow_add,pow_mul w]

public lemma forward_ray (s : c ∈ M) (e : point c p m = p) (b : ‖w‖ = 1)
    (a : Tendsto (path c w) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (path c (w^(2^m:ℕ))) (𝓝[>] 0) (𝓝 p) := by
  have d : 0 < (2:ℝ)^m := by positivity
  have l : Tendsto (fun t : ℝ ↦ t/2^m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun t : ℝ ↦ t/2^m) (𝓝[>] 0) (𝓝 (0/2^m)) from
        (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _)
    filter_upwards [self_mem_nhdsWithin] with t h
    exact div_pos h d
  have y := (iterate_entire c m p (mem_univ _)).continuousAt.tendsto.comp (a.comp l)
  rw [show (quad c)^[m] p = p from e] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  change point c (path c w (t/2^m)) m = _
  rw [path_iter s b (div_pos h d),mul_div_cancel₀ _ d.ne']

public theorem orbit (s : c ∈ M) (u : 0 < m)
    (e : point c p m = p) (a : 1 < ‖mulAt c p m‖) :
    ∃ h W, Angles m h W ∧ ∀ i, Tendsto (path c (W i)) (𝓝[>] 0) (𝓝 p) := by
  obtain ⟨w,b,⟨i,j,r⟩,t⟩ := landing s u e a
  let T (z : ℂ) := z^(2^m:ℕ)
  have k : IsPeriodicPt T i w := (angle_power w m i).trans r
  let W (n : ℕ) := T^[n] w
  have l (n) : ‖W n‖ = 1 := by
    rw [show W n = _ from angle_power w m n]
    exact elevated b _
  have f (n) : W (n+1) = W n ^ (2^m:ℕ) := iterate_succ_apply' T _ _
  refine ⟨minimalPeriod T w,W,⟨k.minimalPeriod_pos j,l,f,
    isPeriodicPt_minimalPeriod T w,iterate_injOn_Iio_minimalPeriod⟩,?_⟩
  intro n
  induction n with
  | zero => exact t
  | succ n ih => rw [f]; exact forward_ray s e (l n) ih

end Access

end
end MandelbrotArea.Periods.Renorm
