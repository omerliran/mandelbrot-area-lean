module

public import MandelbrotArea.SurgeryTransport
import Mathlib.Analysis.Complex.Schwarz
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
# Early derivatives and parameter speed converge uniformly to zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

public lemma speed_of_small (a : AnalyticOnNhd ℂ f (ball 0 1)) (l : t ≤ 1)
    (v : s < t) (h : MapsTo f (ball 0 t) (ball c δ)) (w : ‖z‖ ≤ s) :
    ‖deriv f z‖ ≤ 2*δ/(t-s) := by
  have m : ball z (t-s) ⊆ ball 0 t :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have r := h (mem_ball_zero_iff.mpr (w.trans_lt v))
  have b : MapsTo f (ball z (t-s)) (closedBall (f z) (2*δ)) := by
    intro x k
    apply mem_closedBall.mpr
    linarith only [mem_ball.mp (h (m k)),mem_ball.mp r,dist_triangle_right (f x) (f z) c]
  exact Complex.norm_deriv_le_div_of_mapsTo_ball
    (a.differentiableOn.mono (m.trans (ball_subset_ball l))) b (sub_pos.mpr v)

public lemma param_speed (p : s < 1) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (c : ℂ) (f : ℂ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) →
      MapsTo f (ball 0 1) (ball c η) → ∀ z, ‖z‖ ≤ s → ‖deriv f z‖ ≤ ε := by
  refine ⟨ε*(1-s)/2,by have := sub_pos.mpr p; positivity,fun c f h k z w ↦ ?_⟩
  exact (speed_of_small h le_rfl p k w).trans ((div_le_iff₀ (sub_pos.mpr p)).mpr (by linarith))

public theorem early_speed (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) → ∀ j, j+N < n →
      ∀ w, ‖w‖ ≤ s → ‖deriv (phase j f) w‖ ≤ ε := by
  let t := (1+s)/2
  have v : s < t := by unfold t; linarith
  have l : t < 1 := by unfold t; linarith
  have r := sub_pos.mpr v
  obtain ⟨η,N,q,h⟩ := early u b (p.trans v.le) l (show 0 < ε*(t-s)/2 by positivity)
  refine ⟨η,N,q,fun n f k m j i w x ↦ ?_⟩
  have y : MapsTo (phase j f) (ball 0 t) (ball (critical j c) (ε*(t-s)/2)) :=
    fun z a ↦ mem_ball.mpr (h n f k m j i z (mem_ball_zero_iff.mp a).le)
  exact (speed_of_small (fun _ g ↦ phase_analytic (k.analytic _ g) j) l.le v y x).trans
    ((div_le_iff₀ r).mpr (by linarith))

end
end MandelbrotArea.Periods.Surgery
