module

public import MandelbrotArea.UniformizePath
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
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# A neighborhood of motions has one common triple bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- A constant for every slice close to a fixed parameter. The comparison
is made in the original label plane. -/
public theorem triples
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ H t z) (ball 0 R))
    (k : ∀ z, H 0 z = z) (u : a ∈ ball (0:ℂ) R) :
    ∃ C ≥ (1:ℝ), ∀ᶠ t in 𝓝 a, ∀ x y z, dist x y ≤ dist x z →
      dist (H t x) (H t y) ≤ C * dist (H t x) (H t z) := by
  obtain ⟨r,q,l⟩ := exists_between (mem_ball.mp u)
  have s := sub_pos.mpr l
  let L := 2*r/(R-r)
  have v : Core 0 R r (R-r) L :=
    ⟨s,(sub_add_cancel _ _).le,(mul_div_cancel₀ _ s.ne').ge⟩
  have b : (0:ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self (dist_nonneg.trans q.le)
  have e := cost_one (le_refl 1) L
  refine ⟨_,e,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr q)] with t h
  intro x y z m
  by_cases i : x = y
  · rw [i,dist_self]
    exact mul_nonneg (zero_le_one.trans e) dist_nonneg
  by_cases j : x = z
  · rw [← j,dist_self] at m
    exact ((dist_pos.mpr i).not_ge m).elim
  by_cases w : y = z
  · rw [w]
    exact le_mul_of_one_le_left dist_nonneg e
  let F := fun t ↦ (H t x-H t y)/(H t x-H t z)
  have A (t) : H t x-H t z ≠ 0 := sub_ne_zero.mpr (fun r ↦ j ((H t).injective r))
  have f : Omits F 0 R := by
    refine ⟨fun y h ↦ ((d _ _ h).sub (d _ _ h)).div
      ((d _ _ h).sub (d _ _ h)) (A y),?_,?_⟩
    · exact fun y _ ↦ div_ne_zero (sub_ne_zero.mpr fun r ↦ i ((H y).injective r)) (A y)
    intro t _ r
    exact w ((H t).injective (sub_right_inj.mp ((div_eq_one_iff_eq (A t)).mp r)))
  have n : ‖F 0‖ ≤ 1 := by
    unfold F
    rw [k,k,k,norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr j),one_mul]
    exact m
  have M := v.apply b (ball_subset_closedBall h) f (le_refl 1) n
  unfold F at M
  rw [norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀ (dist_pos.mpr
    (fun g ↦ j ((H t).injective g)))] at M
  exact M

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle
