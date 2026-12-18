module

public import MandelbrotArea.SurgeryRegion
public import MandelbrotArea.Reversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Finite coefficient tests for derivative tails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- Coefficients of the analytic logarithmic derivative at zero. -/
@[expose] public def logarithmic (f : ℂ → ℂ) (m : ℕ) :=
  coeff (fun z ↦ deriv f z / f z) m

public lemma log_of_exp (h : AnalyticOnNhd ℂ f (ball 0 R))
    (g₀ : AnalyticOnNhd ℂ g (ball 0 R)) (e : 0 < R)
    (w : ∀ z ∈ ball (0:ℂ) R, f z = Complex.exp (g z)) (m : ℕ) :
    logarithmic f m = ((m:ℂ)+1) * coeff (fun z ↦ g z-g 0) (m+1) := by
  rw [← Reversion.diff]
  let G := fun z ↦ g z-g 0
  apply coeff_congr
  filter_upwards [ball_mem_nhds (0:ℂ) e] with z k
  have q : f =ᶠ[𝓝 z] fun t ↦ Complex.exp (g t) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds k) (fun t a ↦ w t a)
  have t := (g₀ z k).differentiableAt.hasDerivAt
  have d := (h z k).differentiableAt.hasDerivAt
  have l := d.unique (t.cexp.congr_of_eventuallyEq q)
  change deriv f z / f z = deriv G z
  rw [l,w z k,show deriv G z = _ from (t.sub_const (g 0)).deriv]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

public lemma coefficient_bound (g₀ : AnalyticOnNhd ℂ g (ball 0 (2*r)))
    (p : 0 < r) (e : ∀ z ∈ sphere (0:ℂ) r, ‖g z‖ ≤ B) (m : ℕ) :
    r^m * ‖coeff g m‖ ≤ B := by
  have u := closedBall_subset_ball (x:=(0:ℂ)) (show r < 2*r by linarith)
  have v := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m p
    (g₀.differentiableOn.diffContOnCl_ball u) e
  rw [coeff,norm_div,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right v (Nat.cast_nonneg m.factorial)) (by positivity)).trans_eq ?_
  have a : 0 < (m.factorial:ℝ) := by positivity
  field_simp

public theorem log_bound (h : AnalyticOnNhd ℂ f (ball 0 (2*r))) (p : 0 < r)
    (u : ∀ z ∈ ball (0:ℂ) (2*r), f z ≠ 0) (d : 1 < A)
    (w : ∀ z ∈ ball (0:ℂ) (2*r), ‖f z‖ ≤ A*‖f 0‖) (m : ℕ) :
    r^(m+1) * ‖logarithmic f m‖ ≤ 2*Real.log A*((m:ℝ)+1) := by
  obtain ⟨g,g₀,_,t⟩ := h.exists_log u
  have k : 0 < 2*r := by positivity
  have z₀ := mem_ball_self (x:=(0:ℂ)) k
  let G := fun z ↦ g z-g 0
  have a : AnalyticOnNhd ℂ G (ball 0 (2*r)) :=
    fun z v ↦ (g₀ z v).sub analyticAt_const
  have b (z) (v : z ∈ ball (0:ℂ) (2*r)) : (G z).re ≤ Real.log A := by
    have q := Real.log_le_log (norm_pos_iff.mpr (u _ v)) (w _ v)
    rw [Real.log_mul (one_pos.trans d).ne' (norm_ne_zero_iff.mpr (u _ z₀)),t z v,t _ z₀,
      Complex.norm_exp,Complex.norm_exp,Real.log_exp,Real.log_exp] at q
    unfold G
    rw [Complex.sub_re]
    linarith only [q]
  have l (z) (v : z ∈ sphere (0:ℂ) r) : ‖G z‖ ≤ 2*Real.log A := by
    have x := mem_sphere_zero_iff_norm.mp v
    have q := from_real k (Real.log_pos d) a (sub_self _) b
      (mem_ball_zero_iff.mpr (show ‖z‖ < 2*r by linarith))
    rwa [dist_zero_left,x,show 2*r-r = r by ring,mul_div_cancel_right₀ _ p.ne'] at q
  rw [log_of_exp h g₀ k t,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (coefficient_bound a p l (m+1))
    (by positivity : 0 ≤ (m:ℝ)+1)]

end
end MandelbrotArea.Periods.Surgery
