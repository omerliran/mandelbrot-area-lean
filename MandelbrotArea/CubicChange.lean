module

public import MandelbrotArea.CubicDepth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp logarithmic derivative bound away from deep sublevels

The exponential covering and a half-plane Schwarz transform give a
linear bound in the logarithm of the modulus ratio.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

public lemma half_plane (p : 0 < R) (b : 0 < B)
    (u : AnalyticOnNhd ℂ f (ball c R)) (e : f c = 0)
    (h : ∀ z ∈ ball c R, (f z).re ≤ B) :
    R * ‖deriv f c‖ ≤ 2*B := by
  let g := fun z ↦ f z / (2*(B:ℂ) - f z)
  have t (z) (m : z ∈ ball c R) : 2*(B:ℂ)-f z ≠ 0 := by
    have w : 0 < (2*(B:ℂ)-f z).re := by
      simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.ofReal_re,
        Complex.im_ofNat,zero_mul,sub_zero]
      linarith [h z m]
    exact fun s ↦ by rw [s,Complex.zero_re] at w; exact lt_irrefl _ w
  have v : DifferentiableOn ℂ g (ball c R) :=
    u.differentiableOn.div (u.differentiableOn.const_sub _) t
  have k : MapsTo g (ball c R) (closedBall (g c) 1) := by
    intro z m
    rw [show g c = 0 by simp [g,e],mem_closedBall_zero_iff]
    unfold g
    rw [norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    suffices (f z).re * (f z).re ≤ (2*B-(f z).re)*(2*B-(f z).re) by
      simpa [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [h z m]
  have a := (u c (mem_ball_self p)).differentiableAt.hasDerivAt
  have j : deriv g c = deriv f c / (2*(B:ℂ)) := by
    have l := (a.fun_div (a.const_sub (2*(B:ℂ))) (t c (mem_ball_self p))).deriv
    simp only [e,zero_mul,sub_zero] at l
    refine l.trans ?_
    have : (B:ℂ) ≠ 0 := by exact_mod_cast b.ne'
    field_simp
  have s := Complex.norm_deriv_le_div_of_mapsTo_ball v k p
  rw [j,norm_div,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg b.le,
    div_le_div_iff₀ (by positivity) p] at s
  linarith only [s]

public theorem logarithmic_change (p : 0 < R) (b : 0 < B)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ z ∈ ball c R, 1 ≤ B * ‖f z‖)
    (a : 1 < B * ‖f c‖) :
    R * ‖deriv f c‖ ≤ 2*Real.log (B*‖f c‖)*‖f c‖ := by
  have l (z) (m : z ∈ ball c R) : 0 < ‖f z‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h z m)) b.le
  obtain ⟨g,v,_,e⟩ := u.exists_log fun z m ↦ norm_pos_iff.mp (l z m)
  have w : c ∈ ball c R := mem_ball_self p
  have d (z) (m : z ∈ ball c R) : Real.log ‖f z‖ = (g z).re := by
    rw [e _ m,Complex.norm_exp,Real.log_exp]
  have r : AnalyticOnNhd ℂ (fun z ↦ g c - g z) (ball c R) :=
    fun z m ↦ analyticAt_const.sub (v z m)
  have k := half_plane p (Real.log_pos a) r (sub_self _) (by
    intro z m
    have t := Real.log_nonneg (h z m)
    rw [Real.log_mul b.ne' (l _ m).ne',d _ m] at t
    rw [Complex.sub_re,Real.log_mul b.ne' (l _ w).ne',d _ w]
    linarith)
  have t := (v c w).differentiableAt.hasDerivAt
  have s := (t.cexp.congr_of_eventuallyEq
    (show f =ᶠ[𝓝 c] fun z ↦ Complex.exp (g z) from (isOpen_ball.eventually_mem w).mono e)).deriv
  rw [(t.const_sub (g c)).deriv,norm_neg] at k
  rw [s,← e c w,norm_mul,mul_comm ‖f c‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (norm_nonneg _)

end
end MandelbrotArea.Periods.Renorm.Visits
