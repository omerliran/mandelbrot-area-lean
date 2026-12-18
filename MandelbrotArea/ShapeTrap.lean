module

public import MandelbrotArea.ShapeCenters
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
Persistence of attracting points and a uniform displacement estimate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem stable_fixed (p : 0 < r) (u : 0 < ε) (h : AnalyticOnNhd ℂ F (closedBall z r))
    (v : ∀ y ∈ closedBall z r, dist (F y) z ≤ r-2*ε) (t : dist (F z) z ≤ ε) :
    ∃ y ∈ ball z r, F y = y ∧ ‖deriv F y‖ < 1 := by
  have a : AnalyticOnNhd ℂ (fun w ↦ F w-w) (closedBall z r) :=
    fun _ e ↦ (h _ e).sub analyticAt_id
  have g : ‖F z-z-0‖ < 2*ε := by rw [sub_zero,← dist_eq_norm]; linarith only [t,u]
  obtain ⟨y,e,k⟩ := cover p a (show 0 < 2*ε by positivity) (mem_ball_self p) g (by
    intro w hw
    rw [sub_zero,← dist_eq_norm]
    linarith only [v w (sphere_subset_closedBall hw),mem_sphere.mp hw,dist_triangle_left w z (F w)])
  have m : F y = y := sub_eq_zero.mp k
  have l : y ∈ ball z r := mem_ball.mpr (by
    have j := v _ e
    rw [m] at j
    linarith only [j,u])
  have b : StrictImage (ball z r) (closedBall z (r-2*ε)) F (r+‖z‖) := by
    refine ⟨by positivity,?_,isOpen_ball,isCompact_closedBall _ _,
      closedBall_subset_ball (by linarith only [u]),
      h.differentiableOn.mono ball_subset_closedBall,fun w f ↦
        mem_closedBall.mpr (v w (ball_subset_closedBall f))⟩
    intro x hx
    rw [mem_ball_zero_iff]
    have d := mem_ball.mp hx
    rw [dist_eq_norm] at d
    linarith only [d,norm_sub_norm_le x z]
  exact ⟨y,l,m,b.attracts l m⟩

public theorem small_trap (h : Attracts a z k) (o : 0 < d) :
    ∃ r ε : ℝ, 0 < r ∧ r ≤ d ∧ 0 < ε ∧ ε ≤ d ∧
      ∀ y ∈ closedBall z r, dist ((quad a)^[k] y) z ≤ r-3*ε := by
  obtain ⟨μ,f,m⟩ := h.derivative
  obtain ⟨K,g,j⟩ := exists_between m
  have y := (continuousAt_dslope_same.mpr f.differentiableAt).norm
  have t : ‖dslope ((quad a)^[k]) z z‖ < K := by rw [dslope_same,f.deriv]; exact g
  obtain ⟨b,s,u⟩ := nhds_basis_closedBall.eventually_iff.mp
    (y.eventually_lt continuousAt_const t)
  let r := min b d
  have p := lt_min s o
  let ε := min (r*(1-K)/3) d
  have i : 0 < ε := lt_min (by have : 0 < 1-K := sub_pos.mpr j; unfold r; positivity) o
  refine ⟨r,ε,p,min_le_right _ _,i,min_le_right _ _,?_⟩
  intro w v
  have l := u (closedBall_subset_closedBall (min_le_left _ _) v)
  have e := congrArg norm (sub_smul_dslope ((quad a)^[k]) z w)
  rw [smul_eq_mul,norm_mul,← dist_eq_norm,h.fix,← dist_eq_norm] at e
  have a₁ := mul_le_mul (mem_closedBall.mp v) (le_of_lt l) (norm_nonneg _) p.le
  linarith only [e,a₁,show ε ≤ r*(1-K)/3 from min_le_left _ _]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
