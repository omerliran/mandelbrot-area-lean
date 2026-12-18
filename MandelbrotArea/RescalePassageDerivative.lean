module

public import MandelbrotArea.RescaleFactorExclude
public import MandelbrotArea.RimReturnGapTubeInject
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Derivative control along paths of local injectivity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public theorem end_slope (T : ℝ) (v : 1 ≤ M) (e : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {S : Set ℂ} {d : ℝ} {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f univ → 0 < d →
      (∀ z ∈ S, dist z c ≤ T*d) →
      (∀ z ∈ S, z ≠ c → Crossing S (ε*d) c z → InjOn f (ball z (d/M))) →
      (∀ δ : ℝ, 0 < δ → Crossing S (δ*d) c x) →
      ‖deriv f x‖ ≤ C*‖deriv f c‖ := by
  let δ := min ε (1/(32*M))
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨m,g⟩ := capacity T p
  refine ⟨2^(2*m+1),by positivity,?_⟩
  intro c x S d f a r u h U
  let P := fun i : ℕ ↦ fun z ↦ Crossing S (ε*d) c z ∧
    ‖deriv f z‖ ≤ 2^i * ‖deriv f c‖
  suffices W : P (2*m+1) x from W.2
  apply Growth.propagate (P:=P) g r u (U _ p)
  · exact ⟨fun _ v _ ↦ v,by simp⟩
  · intro i z b
    exact ⟨b.1,b.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)) (norm_nonneg _))⟩
  intro i z j w k t b
  have y : Crossing S (ε*d) c w := fun P q E ↦ E z j w k
    (t.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) r.le)) (b.1 P q E)
  refine ⟨y,?_⟩
  by_cases q : w = c
  · rw [q]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have V := h w k q y
  have D : dist z w ≤ d/(32*M) := by
    rw [show d/(32*M) = 1/(32*M)*d by ring]
    exact t.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) r.le)
  have o : 0 < d/M := by positivity
  rw [show d/(32*M) = d/M/32 by ring] at D
  have W : ball z (d/M/2) ⊆ ball w (d/M) :=
    ball_subset_ball' (by linarith only [D,o])
  have Z := (physical_growth (a.mono (subset_univ _)) (V.mono W)
    (by rw [dist_comm];linarith only [D,o] : 8*dist w z < d/M/2)).2
  rw [pow_succ',mul_assoc]
  exact Z.trans (mul_le_mul_of_nonneg_left b.2 (by norm_num))

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
