module

public import MandelbrotArea.PerturbHomeomorph
public import MandelbrotArea.SlitCompactness
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local uniform convergence of bounded analytic families
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

variable {ι : Type} {Y : ι → ℂ → ℂ} {l : Filter ι}

public lemma compact_estimate (u : AnalyticOnNhd ℂ f (ball 0 1))
    (b : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ K) (p : 0 < r) (j : ‖x‖+r ≤ 1)
    (m : y ∈ ball x r) : dist (f y) (f x) ≤ 2*K/r*dist y x := by
  have s : ball x r ⊆ ball (0:ℂ) 1 := ball_subset_ball' (by rw [dist_zero_right];linarith)
  have t : MapsTo f (ball x r) (closedBall (f x) (2*K)) := by
    intro w k
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith only [b w (mem_ball_zero_iff.mp (s k)),b x
        (mem_ball_zero_iff.mp (s (mem_ball_self p)))])
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (u.mono s).differentiableOn t m

public lemma uniform_limit [l.NeBot] (u : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1))
    (b : ∀ i z, ‖z‖ < 1 → ‖Y i z‖ ≤ K)
    (t : ∀ z, ‖z‖ < 1 → Tendsto (fun i ↦ Y i z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn Y g l (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε p x v
  let r := 1-‖x‖
  have a : 0 < r := sub_pos.mpr (mem_ball_zero_iff.mp v)
  have d : ‖x‖+r ≤ 1 := by unfold r;linarith
  have s : ball x r ⊆ ball (0:ℂ) 1 := ball_subset_ball' (by rw [dist_zero_right];linarith)
  have q : 0 < ε/4 := by positivity
  have m : ∀ᶠ y in 𝓝 x, 2*K/r * dist y x < ε/4 :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using q : 2*K/r * dist x x < ε/4))
  refine ⟨ball x r ∩ {y | 2*K/r*dist y x < ε/4},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ a) m),?_⟩
  have j := t x (mem_ball_zero_iff.mp v)
  filter_upwards [Metric.tendsto_nhds.mp j _ q] with i e
  intro y h
  have w (i) : dist (Y i y) (Y i x) ≤ ε/4 :=
    (compact_estimate (u i) (b i) a d h.1).trans (le_of_lt h.2)
  have c : dist (g y) (g x) ≤ ε/4 := le_of_tendsto
    ((t y (mem_ball_zero_iff.mp (s h.1))).dist j) (Eventually.of_forall w)
  linarith [dist_triangle (g y) (g x) (Y i y),dist_triangle (g x) (Y i x) (Y i y),
    dist_comm (g x) (Y i x),dist_comm (Y i x) (Y i y),w i]

public lemma bounded_family (L : Ultrafilter ι)
    (u : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1))
    (b : ∀ i z, ‖z‖ < 1 → ‖Y i z‖ ≤ K) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 1) ∧
      ∀ z, ‖z‖ < 1 → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 (g z)) := by
  have h (z : ℂ) : ∃ y, ‖z‖ < 1 → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 y) := by
    by_cases p : ‖z‖ < 1
    · obtain ⟨x,d⟩ := Univalent.cluster L (fun i ↦ Y i z) (fun i ↦ b i z p)
      exact ⟨x,fun _ ↦ d⟩
    exact ⟨0,fun t ↦ (p t).elim⟩
  choose g q using h
  have v := uniform_limit u b q
  have d := v.differentiableOn (Eventually.of_forall fun i ↦ (u i).differentiableOn) isOpen_ball
  exact ⟨g,d.analyticOnNhd isOpen_ball,q⟩

end
end MandelbrotArea.Periods.Perturbation
