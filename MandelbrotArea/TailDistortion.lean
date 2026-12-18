module

public import MandelbrotArea.TransportEstimate
public import MandelbrotArea.OrbitCharts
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

/-!
For a quadratic-like return with target coordinate w of zero,
bound the transported phase quantity on the corresponding inverse
branch. All distortion constants are independent of the period.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm

variable {a c z : ℂ} {φ ψ : ℂ → ℂ} {n : ℕ} {U V : Set ℂ}

public lemma reverse_lower {f : ℂ → ℂ} (u : AnalyticOnNhd ℂ f (ball 0 1))
    (b : InjOn f (ball 0 1)) (p : ‖z‖ < 1) :
    (1-‖z‖)*‖z‖*‖deriv f z‖ ≤ 4 * ‖f 0 - f z‖ := by
  let r := (1-‖z‖)*‖z‖
  have v : ball z r ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; unfold r; nlinarith [norm_nonneg z])
  have t : (0:ℂ) ∉ ball z r := by
    rw [mem_ball,dist_zero_left]
    unfold r
    nlinarith [sq_nonneg ‖z‖]
  by_contra! e
  have g := koebe_quarter' (u.mono v) (b.mono v)
  obtain ⟨x,hx,w⟩ := g (show f 0 ∈ _ by
    rw [mem_ball,dist_eq_norm]
    unfold r
    linarith)
  exact t ((b (v hx) (mem_ball_self one_pos) w) ▸ hx)

namespace ChartsAt
variable (h : Charts c n U V φ ψ) (k : z ∈ disk)
include h k

public lemma tangent : ‖(orbit c (tailChart c n U ψ z) n).2‖ *
    ‖deriv (tailChart c n U ψ) z‖ = ‖deriv ψ z‖ := by
  have t : ((quad c)^[n] ∘ tailChart c n U ψ) =ᶠ[𝓝 z] ψ := by
    filter_upwards [isOpen_ball.mem_nhds k] with w hw using h.tail_equation hw
  have e := t.deriv_eq
  rw [deriv_comp _ (iterate_entire c _ _ (mem_univ _)).differentiableAt
    (h.tail_analytic z k).differentiableAt,(state c _ n).2.deriv] at e
  rw [← norm_mul,e]

public lemma expansion : ‖(orbit c (tailChart c n U ψ z) n).2‖ * (1-‖z‖)^4 ≤
    16*‖dyn c n‖ := by
  have m := tangent h k
  have v : ‖z‖ < 1 := mem_ball_zero_iff.mp k
  have l := (Univalent.reverse_growth h.tail_analytic h.tail_inj v).2
  have s := Univalent.derivative_upper h.target.analytic h.target.bij.injOn v
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr v) _),← h.tail_deriv,norm_mul] at s
  have p : 0 < ‖deriv (tailChart c n U ψ) 0‖ := norm_pos_iff.mpr
    (h.tail_inj.deriv_ne_zero isOpen_ball Charts.center_mem
      (h.tail_analytic _ Charts.center_mem))
  apply le_of_mul_le_mul_right _ p
  have e := mul_le_mul_of_nonneg_left l (norm_nonneg (orbit c (tailChart c n U ψ z) n).2)
  rw [show ‖(orbit c (tailChart c n U ψ z) n).2‖ *
    (8*‖deriv (tailChart c n U ψ) z‖) = 8*‖deriv ψ z‖ by rw [mul_left_comm,m]] at e
  linarith [mul_le_mul_of_nonneg_right e (pow_nonneg (sub_nonneg.mpr v.le) 3),
    mul_le_mul_of_nonneg_left v.le (mul_nonneg (norm_nonneg (dyn c n)) p.le)]

public lemma phase (e : ψ z = 0) :
    phaseValue c n (tailChart c n U ψ z) * (1-‖z‖)^6 ≤ 64 * ‖dyn c (n+1)‖ := by
  let d := ‖(orbit c (tailChart c n U ψ z) n).2‖
  let x := ‖c-tailChart c n U ψ z‖
  let s := 1-‖z‖
  have u : 0 ≤ d := norm_nonneg _
  have v : ‖z‖ < 1 := mem_ball_zero_iff.mp k
  have w : 0 < s := sub_pos.mpr v
  have t := (Univalent.recentered h.tail_analytic h.tail_inj v).1
  rw [h.tail_zero] at t
  have f : s*x*d ≤ 2*‖z‖*‖deriv ψ z‖ := by
    rw [← tangent h k]
    unfold d s x
    linarith [mul_le_mul_of_nonneg_right t u,
      mul_le_mul_of_nonneg_right v.le (show 0 ≤ ‖deriv (tailChart c n U ψ) z‖*‖z‖*d
        by positivity)]
  have r := reverse_lower h.target.analytic h.target.bij.injOn v
  rw [h.value,e,sub_zero] at r
  have b : s^2*x*d ≤ 8*‖critical n c‖ := by
    have y := mul_le_mul_of_nonneg_left f w.le
    unfold s at *
    linarith
  have l : d*s^4 ≤ 16*‖dyn c n‖ := expansion h k
  have p := mul_le_mul b l (by positivity) (by positivity)
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
  change d^2*x*s^6 ≤ _
  linarith

end ChartsAt

end
end MandelbrotArea.Rigidity
