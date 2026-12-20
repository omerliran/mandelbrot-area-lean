module

public import MandelbrotArea.SurgeryRootFloorSignedChange
public import MandelbrotArea.SurgeryMassClockCoverage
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Variation in the full list of reciprocal derivatives in the dynamical disk
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- A common list of Cauchy bounds controls the whole sample in
the sum of the absolute errors. -/
public theorem sample_change {F : ℕ → ℂ → ℂ} (p : 0 < R)
    (g : ∀ i ≤ m, AnalyticOnNhd ℂ (F i) (ball c (R/2)) ∧
      ∀ y ∈ ball c (R/2), ‖F i y‖ < b i)
    (h : dist x c ≤ R/8) :
    (∑ i ∈ Finset.range (m+1), ‖F i x - F i c‖) ≤
      16*dist x c/R*(∑ i ∈ Finset.range (m+1), b i) := by
  rcases dist_nonneg (x:=x) (y:=c) |>.eq_or_lt with e|e
  · rw [eq_of_dist_eq_zero e.symm]
    simp
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i l
  obtain ⟨a,g⟩ := g _ (Nat.le_of_lt_succ (Finset.mem_range.mp l))
  have z := local_variation p a g (show 2*dist x c ≤ R/4 by linarith only [h])
    (mem_ball.mpr (show dist x c < 2*dist x c by linarith only [e]))
  exact z.le.trans_eq (by ring)

/-- There is no requirement that the iterate be injective on the disk. -/
public theorem phase_change :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c x : ℂ} {m : ℕ} {r : ℝ}, c ∉ attracting →
      Clear c m r → dist x c ≤ r^2/8 →
      (∑ i ∈ Finset.range (m+1), ‖(deriv ((quad c)^[i]) x)⁻¹-(dyn c i)⁻¹‖) ≤
        K*dist x c/r^2*weights c m := by
  obtain ⟨A,u,H⟩ := simultaneous
  refine ⟨16*A,by linarith only [u],?_⟩
  intro c x m r s h q
  obtain ⟨b,_,G,M⟩ := H s h
  let F := fun (i : ℕ) (x : ℂ) ↦ (deriv ((quad c)^[i]) x)⁻¹
  have g (i) (l : i ≤ m) : AnalyticOnNhd ℂ (F i) (ball c (r^2/2)) ∧
      ∀ y ∈ ball c (r^2/2), ‖F i y‖ < b i := by
    obtain ⟨v,W⟩ := G _ l
    have J (y) (Y : y ∈ ball c (r^2/2)) :=
      pos_of_mul_pos_right (one_pos.trans (W _ Y)) v.le
    refine ⟨((iterate_entire c i).deriv.mono (subset_univ _)).inv
      (fun y Y ↦ norm_pos_iff.mp (J y Y)),?_⟩
    intro y Y
    unfold F
    rw [norm_inv,← one_div,div_lt_iff₀ (J _ Y)]
    exact W _ Y
  have D := sample_change (sq_pos_of_pos h.pos) g q
  refine le_trans (le_of_eq ?_) (D.trans ((mul_le_mul_of_nonneg_left M
    (show 0 ≤ 16*dist x c/r^2 by positivity)).trans_eq (by ring)))
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [(state c c i).2.deriv]
  rfl

end
end MandelbrotArea.Periods.Surgery.RootFloor
