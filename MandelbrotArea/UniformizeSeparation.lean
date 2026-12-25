module

public import MandelbrotArea.UniformizePair
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius

/-!
# A direct separation proof for bounded limits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

/-- A bounded limit of injective functions with two distinct limiting
marks is injective. Use a root estimate around any prospective collision. -/
public theorem distinct (o : IsOpen U) (s : IsPreconnected U)
    (d : ∀ i, Fixed (F i) U a) (h : AnalyticOnNhd ℂ f U)
    (t : ∀ z ∈ U, Tendsto (fun i ↦ F i z) L (𝓝 (f z)))
    (u : a ∈ U) (v : b ∈ U) (k : f a ≠ f b) : InjOn f U := by
  intro x i y j e
  by_contra ne
  obtain ⟨r,p,m⟩ := Metric.mem_nhds_iff.mp
    ((o.inter isClosed_singleton.isOpen_compl).mem_nhds
      (show y ∈ U ∩ ({x} : Set ℂ)ᶜ from ⟨j,Ne.symm ne⟩))
  have near : f =ᶠ[𝓝 y] fun _ ↦ f x := by
    filter_upwards [ball_mem_nhds y (show 0 < r/192 by positivity)] with z hz
    have b₀ := mem_ball.mp hz
    have r₀ := (m (show z ∈ ball y r from mem_ball.mpr (by linarith))).1
    by_contra a₀
    obtain ⟨n,n₀,n₁⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).eventually
        (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr a₀))))).exists
    have l : (1/8:ℝ)^n ≤ ‖f y - f x‖ := by
      apply ge_of_tendsto ((t y j).sub (t x i)).norm
      filter_upwards [((t z r₀).sub (t x i)).norm.eventually (lt_mem_nhds n₁)] with w h₀
      have c : ball y (r/2) ⊆ U ∩ ({x} : Set ℂ)ᶜ := (ball_subset_ball (by linarith : r/2 ≤ r)).trans m
      apply Rigidity.persistence (c:=z) (f:=fun z ↦ F w z - F w x) n₀ p
        (((d w).analytic.mono (c.trans inter_subset_left)).fun_sub analyticOnNhd_const)
        _ _ (by linarith) h₀.le
      · intro a' l'
        exact sub_ne_zero.mpr (fun q ↦ (c l').2 ((d w).inj (c l').1 i q))
      intro a' l'
      exact (norm_sub_le _ _).trans (by
        have s₁ := mem_ball_zero_iff.mp ((d w).into (c l').1)
        have s₂ := mem_ball_zero_iff.mp ((d w).into i)
        linarith)
    rw [e,sub_self,norm_zero] at l
    exact (not_lt.mpr l) (by positivity)
  have w := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const s j near
  exact k ((w u).trans (w v).symm)

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
