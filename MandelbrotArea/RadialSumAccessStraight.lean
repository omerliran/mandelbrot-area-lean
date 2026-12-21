module

public import MandelbrotArea.RadialSumAccessUniform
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
# Landing at all sufficiently small positive times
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

public lemma rescale (q : 1 < R) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ i ≥ k, t * R^i ∈ Icc (1:ℝ) R := by
  have j : 0 < R := zero_lt_one.trans q
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / R^k)] with t h
  obtain ⟨p,l⟩ := h
  have b := (le_div_iff₀' p).mpr ((le_div_iff₀ (pow_pos j k)).mp l)
  obtain ⟨i,v,e⟩ := exists_nat_pow_near ((one_le_pow₀ q.le).trans b) q
  refine ⟨i+1,?_,((div_lt_iff₀' p).mp e).le,?_⟩
  · by_contra! y
    exact (b.trans_lt e).not_ge (pow_le_pow_right₀ q.le y.le)
  rw [pow_succ,← mul_assoc]
  exact mul_le_of_le_one_left j.le ((le_div_iff₀' p).mp v)

public theorem straight (s : c ∈ M) (q : 1 < n) (r : ‖w‖ = 1) (P : p ∈ body c)
    (b : 0 < x.re) (a : Tendsto (fun i ↦ sample c w n i x) atTop (𝓝 p)) :
    Tendsto (path c w) (𝓝[>] 0) (𝓝 p) := by
  have j : 1 < (n:ℝ) := by exact_mod_cast q
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨N,t⟩ := eventually_atTop.1
    (uniform_times s (Nat.zero_lt_of_lt q) r P b a j.le e)
  filter_upwards [rescale j N] with v h
  obtain ⟨i,l,k⟩ := h
  have u := t i l _ k
  have y : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sample at u
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,neg_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ y),mul_comm] at u
  rw [path,Complex.ofReal_exp,Complex.ofReal_neg]
  exact u

end Access

end
end MandelbrotArea.Periods.Renorm
