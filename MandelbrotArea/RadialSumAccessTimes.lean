module

public import MandelbrotArea.RadialSumAccessSpread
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
# Analytic control of external rays at scaled complex times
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

public lemma time_bounds (q : 0 < n) (r : ‖w‖ = 1) (a : 0 < z.re) (b : z.re ≤ R)
    (i : ℕ) :
    Real.exp (-R) ≤ ‖w * Complex.exp (-z/(n:ℂ)^i)‖ ∧
      ‖w * Complex.exp (-z/(n:ℂ)^i)‖ < 1 := by
  have h : 1 ≤ (n:ℝ)^i := one_le_pow₀ (by exact_mod_cast q)
  have k : 0 < (n:ℝ)^i := zero_lt_one.trans_le h
  rw [norm_mul,r,one_mul,Complex.norm_exp,
    show (n:ℂ)^i = (((n:ℝ)^i : ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_re,Complex.neg_re,neg_div,Real.exp_le_exp,
    Real.exp_lt_one_iff,neg_le_neg_iff,neg_lt_zero]
  exact ⟨(div_le_self a.le h).trans b,div_pos a k⟩

public lemma sample_valid (s : c ∈ M) (q : 0 < n) (r : ‖w‖ = 1)
    (a : 0 < z.re) (b : z.re ≤ R) (i : ℕ) :
    AnalyticAt ℂ (sample c w n i) z ∧
      Real.exp (-R) ≤ value c (sample c w n i z) ∧ value c (sample c w n i z) < 1 := by
  obtain ⟨l,t⟩ := time_bounds q r a b i
  have p := (Real.exp_pos _).trans_le l
  refine ⟨?_,?_⟩
  · have k : AnalyticAt ℂ (fun u ↦ w * Complex.exp (-u/(n:ℂ)^i)) z :=
      analyticAt_const.mul (analyticAt_id.neg.div_const.cexp)
    exact (slice_analytic s _ ⟨p,t⟩).comp (f:=fun u ↦ w * Complex.exp (-u/(n:ℂ)^i)) k
  unfold sample
  rw [slice_value s p t]
  exact ⟨l,t⟩

public lemma sample_bound (s : c ∈ M) (q : 0 < n) (r : ‖w‖ = 1) (P : p ∈ body c)
    (k : ∀ z ∈ ball x R, 0 < z.re) :
    ∃ A : ℝ, ∀ i : ℕ,
      AnalyticOnNhd ℂ (fun z ↦ sample c w n i z - p) (ball x R) ∧
      ∀ z ∈ ball x R, sample c w n i z ≠ p ∧ dist (sample c w n i z) p < A := by
  obtain ⟨B,t⟩ := uniform_bound (Real.exp_pos (-(R+‖x‖)))
  have u (z : ℂ) (l : z ∈ ball x R) : z.re ≤ R+‖x‖ := by
    rw [mem_ball,dist_eq_norm] at l
    linarith [Complex.re_le_norm z,norm_sub_norm_le z x]
  refine ⟨B+‖p‖,fun i ↦ ⟨fun z l ↦
    (sample_valid s q r (k z l) (u z l) i).1.sub analyticAt_const,fun z l ↦ ?_⟩⟩
  obtain ⟨a,b⟩ := (sample_valid s q r (k z l) (u z l) i).2
  exact ⟨avoid s P b,lt_of_le_of_lt (dist_le_norm_add_norm _ _)
    (add_lt_add_left (t s a) _)⟩

end Access

end
end MandelbrotArea.Periods.Renorm
