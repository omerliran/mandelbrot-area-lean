module

public import MandelbrotArea.ShapeInside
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
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Two-sided area comparison by a thin annulus in multiplier coordinates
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

public lemma outer (p : 0 < δ) (v : NearCurve F δ) :
    F '' ball 0 1 ⊆ Interior.parameter '' ball 0 (1+δ) := by
  rintro _ ⟨w,t,rfl⟩
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*F w) (n := 2) (by decide)
  have k : ‖w-(1+y)‖ < δ ∨ ‖w-(1-y)‖ < δ := by
    by_contra! e
    have b := mul_le_mul e.1 e.2 p.le (norm_nonneg _)
    rw [← norm_mul,show (w-(1+y))*(w-(1-y)) = 4*(F w-Interior.parameter w) by
      unfold Interior.parameter; linear_combination -hy,norm_mul,Complex.norm_ofNat] at b
    nlinarith only [b,v w t,sq_pos_of_pos p]
  have u (z : ℂ) (h : ‖w-z‖ < δ) : z ∈ ball (0:ℂ) (1+δ) := by
    rw [mem_ball_zero_iff]
    have a := norm_sub_norm_le z w
    rw [norm_sub_rev] at a
    linarith only [a,mem_ball_zero_iff.mp t,h]
  rcases k with r|r
  · refine ⟨1+y,u _ r,?_⟩
    unfold Interior.parameter
    linear_combination -hy/4
  · refine ⟨1-y,u _ r,?_⟩
    unfold Interior.parameter
    linear_combination -hy/4

@[expose] public def shell (δ : ℝ) := ball (0:ℂ) (1+δ) \ ball 0 (1-δ)
@[expose] public def edge (δ : ℝ) := Interior.parameter '' shell δ

public lemma sandwich (p : 0 < δ) (q : δ < 1) (u : AnalyticOnNhd ℂ F (ball 0 1))
    (v : NearCurve F δ) :
    F '' ball 0 1 ⊆ Interior.cardioid ∪ edge δ ∧
    Interior.cardioid ⊆ F '' ball 0 1 ∪ edge δ := by
  have g {V : Set ℂ} (m : Interior.parameter '' ball 0 (1-δ) ⊆ V) :
      Interior.parameter '' ball 0 (1+δ) ⊆ V ∪ edge δ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases e : z ∈ ball (0:ℂ) (1-δ)
    · exact .inl (m ⟨z,e,rfl⟩)
    · exact .inr ⟨z,⟨hz,e⟩,rfl⟩
  exact ⟨(outer p v).trans (g (image_mono (ball_subset_ball (by linarith)))),
    (image_mono (ball_subset_ball (show 1 ≤ 1+δ by linarith))).trans (g (inner p q u v))⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
