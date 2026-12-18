module

public import MandelbrotArea.CubicFactor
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Interior form of the polynomial derivative estimate

Remove the exact power of the multiplier, apply the maximum principle
to the reciprocal and use the no-attractor bound on the rim.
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

public lemma disk_unit (u : AnalyticOnNhd ℂ f (closedBall 0 1))
    (v : ∀ z ∈ closedBall (0:ℂ) 1, z ≠ 0 → f z ≠ 0) (e : HasOrder k f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, g z ≠ 0 ∧ f z = z^k * g z := by
  obtain ⟨h,d,a,j⟩ := e
  let g := fun z ↦ if z = (0:ℂ) then h z else f z / z^k
  refine ⟨g,?_,?_⟩
  · intro z l
    by_cases t : z = 0
    · subst z
      apply d.congr
      filter_upwards [j] with y s
      by_cases p : y = 0
      · simp [g,p]
      · simp [g,p,s,mul_div_cancel_left₀ _ (pow_ne_zero k p)]
    apply ((u z l).div (analyticAt_id.pow k) (pow_ne_zero _ t)).congr
    filter_upwards [eventually_ne_nhds t] with y s
    simp only [g,ite_eq_right s]
    rfl
  intro z m
  by_cases p : z = 0
  · subst z
    simpa [g] using And.intro a j.self_of_nhds
  simp only [g,ite_eq_right p]
  exact ⟨div_ne_zero (v _ m p) (pow_ne_zero _ p),
    (mul_div_cancel₀ _ (pow_ne_zero _ p)).symm⟩

public lemma max_on_disk (u : AnalyticOnNhd ℂ f (closedBall 0 1))
    (v : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ A) (s : z ∈ closedBall (0:ℂ) 1) :
    ‖f z‖ ≤ A := by
  rw [← closure_ball _ one_ne_zero] at u s
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    u.differentiableOn.diffContOnCl ?_ s
  intro w hw
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at hw
  exact v w hw

public theorem bounded_unit (H : ↑components) (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, g z ≠ 0 ∧
        dyn (Arc.extended H z) n = z^(n/period H) * g z ∧
        ‖g z‖⁻¹ ≤ ((n:ℝ)+1)^3 ∧ ‖g z‖ ≤ 4^n := by
  obtain ⟨g,u,t⟩ := disk_unit (fun z h ↦ (dyn_analytic _ n).comp (on_chart (H:=H) h))
    (fun z h s ↦ chart_ne H h s n) (chart_order H n)
  simp only [Function.comp_apply] at t
  have k (w : ℂ) (d : ‖w‖ = 1) : ‖dyn (Arc.extended H w) n‖ = ‖g w‖ := by
    rw [(t w (mem_closedBall_zero_iff.mpr d.le)).2,norm_mul,norm_pow,d,one_pow,one_mul]
  refine ⟨g,u,fun z h ↦ ⟨(t z h).1,(t z h).2,?_,?_⟩⟩
  · rw [← norm_inv]
    refine max_on_disk (f:=fun z ↦ (g z)⁻¹) (fun w a ↦ (u w a).inv (t w a).1)
      (fun w d ↦ ?_) h
    rw [norm_inv,← k w d]
    exact (rim_noShort H d n).inverse
  · refine max_on_disk u (fun w d ↦ ?_) h
    rw [← k w d]
    exact (Dirichlet.estimates (frontier_subset (rim_mem H d)).1 n).1

public theorem cubic_chart (H : ↑components) (d : z ∈ closedBall (0:ℂ) 1) (n : ℕ) :
    ‖z‖^(n/period H) ≤ ((n:ℝ)+1)^3 * ‖dyn (Arc.extended H z) n‖ ∧
      ‖dyn (Arc.extended H z) n‖ ≤ 4^n * ‖z‖^(n/period H) := by
  obtain ⟨g,_,t⟩ := bounded_unit H n
  obtain ⟨b,e,a,f⟩ := t z d
  rw [e,norm_mul,norm_pow,mul_comm _ ‖g z‖,← mul_assoc]
  rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr b)] at a
  exact ⟨le_mul_of_one_le_left (by positivity) a, mul_le_mul_of_nonneg_right f (by positivity)⟩

public theorem cubic_interior (H : ↑components) (d : ‖z‖ < 1) (n : ℕ) :
    ‖z‖^(n/period H) ≤ ((n:ℝ)+1)^3 * ‖dyn (Dirichlet.g H z) n‖ := by
  rw [← Arc.restrict H (mem_ball_zero_iff.mpr d)]
  exact (cubic_chart H (mem_closedBall_zero_iff.mpr d.le) n).1

end
end MandelbrotArea.Periods.Renorm.Visits
