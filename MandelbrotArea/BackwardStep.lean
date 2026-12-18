module

public import MandelbrotArea.RootDisks
public import MandelbrotArea.PositiveCrossing
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.LinearCombination

/-!
In one backward step we keep the linear term exactly and bound
only the quadratic error by a nonnegative majorant. The measurements
are made on the original precritical orbit.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

@[expose] public def size (r : ℝ) (v : ℕ → ℂ) (E : ℕ → ℝ) (i : ℕ) :=
  r * ‖v i‖ + E i

public structure Plan (c : ℂ) (r : ℝ) (n : ℕ) (x v : ℕ → ℂ) (E : ℕ → ℝ) : Prop where
  pos : 0 < r
  visit : ∀ i < n, x (i+1) = x i ^ 2 + c
  jet : ∀ i < n, v (i+1) = 2 * x i * v i + 1
  end_x : x n = 0
  end_v : v n = 0
  end_E : E n = 0
  nonneg : ∀ i ≤ n, 0 ≤ E i
  small : ∀ i < n, size r v E i < ‖x i‖
  step : ∀ i < n, E (i+1) + size r v E i ^ 2 ≤ 2*‖x i‖ * E i

public structure Tube (c : ℂ) (r : ℝ) (x v : ℕ → ℂ) (E : ℕ → ℝ)
    (i : ℕ) (g : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ g (ball c r)
  base : g c = x i
  error : ∀ t ∈ ball c r, ‖g t - x i - v i * (t-c)‖ ≤ E i

public lemma Tube.disp (h : Tube c r x v E i g) (b : t ∈ ball c r) :
    ‖g t-x i‖ ≤ size r v E i := by
  have u := norm_sub_norm_le (g t - x i) (v i * (t-c))
  rw [norm_mul,← dist_eq_norm t c] at u
  unfold size
  linarith [h.error t b,mul_le_mul_of_nonneg_left (mem_ball.mp b).le (norm_nonneg (v i))]

namespace Plan
variable (h : Plan c r n x v E)
include h

public lemma size_nonneg (p : i ≤ n) : 0 ≤ size r v E i :=
  add_nonneg (mul_nonneg h.pos.le (norm_nonneg _)) (h.nonneg _ p)

public lemma pos_x (p : i < n) : 0 < ‖x i‖ :=
  (h.size_nonneg p.le).trans_lt (h.small _ p)

public lemma start : Tube c r x v E n (fun _ ↦ 0) :=
  ⟨analyticOnNhd_const,h.end_x.symm,by simp [h.end_x,h.end_v,h.end_E]⟩

variable (p : i < n) (u : Tube c r x v E (i+1) g)
include u p

lemma root_estimate (b : t ∈ ball c r) :
    ‖(g t - t) - x i^2‖ ≤ size r v E i * (2*‖x i‖ - size r v E i) := by
  have a : g t-t-x i^2 = g t - x (i+1) - v (i+1) * (t-c) + 2*x i*v i*(t-c) := by
    rw [h.visit _ p,h.jet _ p]
    ring
  rw [a]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp,← dist_eq_norm t c]
  have s := h.step _ p
  unfold size at s ⊢
  linarith [u.error t b,mul_le_mul_of_nonneg_left (mem_ball.mp b).le
    (by positivity : 0 ≤ 2*‖x i‖*‖v i‖)]

lemma remainder (b : t ∈ ball c r) {z : ℂ} (e : z^2 = g t-t)
    (w : ‖z-x i‖ ≤ size r v E i) :
    ‖z - x i - v i * (t-c)‖ ≤ E i := by
  have j : 2*x i*(z-x i-v i*(t-c)) =
      g t - x (i+1) - v (i+1)*(t-c) - (z-x i)^2 := by
    rw [h.visit _ p,h.jet _ p]
    linear_combination e
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) (h.pos_x p))
  rw [← show ‖(2:ℂ)‖ = 2 by norm_num,← norm_mul,← norm_mul,j,norm_mul (2:ℂ),show ‖(2:ℂ)‖ = 2 by simp]
  refine (norm_sub_le _ _).trans (le_trans ?_ (h.step _ p))
  rw [norm_pow]
  exact add_le_add (u.error _ b) (pow_le_pow_left₀ (norm_nonneg _) w 2)

public theorem down : ∃ f, Tube c r x v E i f ∧ ∀ t ∈ ball c r, quad t (f t) = g t := by
  obtain ⟨f,k,j,b⟩ := root_disk h.pos (h.small _ p) (u.ana.fun_sub analyticOnNhd_id)
    (by rw [u.base,h.visit _ p,add_sub_cancel_right]) (fun _ ↦ h.root_estimate p u)
  refine ⟨f,⟨k,j,fun t ht ↦ h.remainder p u ht (b t ht).1 (b t ht).2⟩,?_⟩
  intro t ht
  rw [quad,(b _ ht).1,sub_add_cancel]

end Plan

end Backward

end
end MandelbrotArea.Rigidity
