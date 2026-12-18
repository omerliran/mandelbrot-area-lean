module

public import MandelbrotArea.SurgeryShieldCompanion
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniform avoidance of every precritical point near the attracting cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma all_depths (a : 0 < q) (m : MapsTo ((quad c)^[q]) U U)
    (v : ∀ y ∈ U, deriv ((quad c)^[q]) y ≠ 0) (b : x ∈ U) (i : ℕ) :
    (quad c)^[i] x ≠ 0 := by
  have t := m.iterate (i/q) b
  rw [← iterate_mul] at t
  have u := v _ t
  rw [(state _ _ _).2.deriv] at u
  have r := point_nonzero u (i%q) (Nat.mod_lt i a)
  rw [point,← iterate_add_apply,Nat.mod_add_div] at r
  exact r

public lemma inner (d : Capture.Large c p n g U) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (b : x ∈ g '' ball 0 (1/32)) (i : ℕ) :
    (quad c)^[i] x ≠ 0 := by
  refine all_depths (Nat.succ_pos n) (d.stable_inner (by norm_num : (1:ℝ)/32 ≤ 1)) ?_ b i
  rintro _ ⟨z,l,rfl⟩
  have v : z ∈ Renorm.disk := ball_subset_ball (by norm_num : (1:ℝ)/32 ≤ 1) l
  obtain ⟨f,a,o,j,q,r⟩ := d.normalize 1
  have u : g ∘ f =ᶠ[𝓝 z] (quad c)^[n+1] ∘ g := by
    filter_upwards [isOpen_ball.eventually_mem v] with x b using by simpa using r x b
  have t := u.deriv_eq
  intro e
  rw [deriv_comp _ (d.chart.analytic _ (o v)).differentiableAt (a _ v).differentiableAt,
    deriv_comp _ (state _ _ _).2.differentiableAt (d.chart.analytic _ v).differentiableAt,
    e,zero_mul] at t
  have w := (mul_eq_zero.mp t).resolve_left
    (d.chart.bij.injOn.deriv_ne_zero isOpen_ball (o v) (d.chart.analytic _ (o v)))
  have y := mem_ball_zero_iff.mp l
  have r := analytic_variation (show ‖z‖ < 1/2 by linarith only [y]) a o
  rw [w,q,pow_one,zero_sub,norm_neg] at r
  linarith only [h,y,r]

public theorem avoidance (d : Capture.Large c p n g U) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (u : (quad c)^[i] y = 0) : ‖deriv g 0‖ ≤ 128 * dist y p := by
  have l : ball (0:ℂ) (1/32) ⊆ Renorm.disk := ball_subset_ball (by norm_num)
  by_contra! t
  have v : y ∈ ball (g 0) (1/32 * ‖deriv g 0‖ / 4) := by
    rw [d.at_zero,mem_ball]
    linarith only [t]
  exact inner d h (koebe_quarter' (d.chart.analytic.mono l)
    (d.chart.bij.injOn.mono l) v) i u

end Shield

end
end MandelbrotArea.Periods.Surgery
