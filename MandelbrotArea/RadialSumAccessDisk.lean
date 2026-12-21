module

public import MandelbrotArea.RadialSumAccessBound
public import MandelbrotArea.SurgeryHarnack
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Propagation of a limit for bounded nonvanishing differences
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

variable {ι : Type} {Z : ι → ℂ → ℂ} {L₀ : Filter ι}

/-- A limit at the centre of a disk spreads over every concentric
closed subdisk for bounded, nonvanishing differences. -/
public lemma uniform_disk (p : 0 < R) (b : 0 ≤ s) (a : s < 1) (A : ℝ)
    (o : ∀ᶠ i in L₀, AnalyticOnNhd ℂ (fun y ↦ Z i y - f y) (ball x R) ∧
      ∀ y ∈ ball x R, Z i y ≠ f y ∧ dist (Z i y) (f y) < A)
    (t : Tendsto (fun i ↦ Z i x) L₀ (𝓝 (f x))) :
    TendstoUniformlyOn Z f L₀ (closedBall x (s*R)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  obtain ⟨δ,q,w⟩ := Surgery.Terminal.small_value b a e A
  filter_upwards [o,Metric.tendsto_nhds.mp t δ q] with i h v
  intro y j
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at v
  exact w (f:=fun z ↦ Z i z - f z) p h.1 (fun z k ↦ sub_ne_zero.mpr (h.2 z k).1)
    (fun z k ↦ by rw [← dist_eq_norm]; exact (h.2 z k).2) v j

public lemma disk_point (p : 0 < R) (A : ℝ)
    (o : ∀ᶠ i in L₀, AnalyticOnNhd ℂ (fun y ↦ Z i y - f y) (ball x R) ∧
      ∀ y ∈ ball x R, Z i y ≠ f y ∧ dist (Z i y) (f y) < A)
    (m : y ∈ closedBall x (1/2*R))
    (t : Tendsto (fun i ↦ Z i x) L₀ (𝓝 (f x))) :
    Tendsto (fun i ↦ Z i y) L₀ (𝓝 (f y)) :=
  (uniform_disk p (by norm_num) (by norm_num) A o t).tendsto_at m

end Access

end
end MandelbrotArea.Periods.Renorm
