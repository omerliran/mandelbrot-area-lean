module

public import MandelbrotArea.QuadWindowAround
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
# Continuing the branch at a center to any fixed outer radius
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
public theorem extend_center (d₀ : 0 < d) (a : 0 < A) (e : period H = n+1)
    (h : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r → r ≤ A →
      Disk (model n) (central H).val r g univ → ∀ z : ℂ, ‖z‖ < r → available n (g z) d) :
    ∃ g, Disk (model n) (central H).val A g univ := by
  have v := half_pos d₀
  have o := aperture_pos
  have i (k : ℕ) : ∃ g, Disk (model n) (central H).val
      (min A ((k:ℝ)*(d/2)+aperture)) g univ := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,zero_add]
      have b := inner_disk e
      have l := ball_subset_ball (α:=ℂ) (x:=0) (min_le_right A aperture)
      exact ⟨_,b.origin,b.analytic.mono l,fun _ q ↦ b.right _ (l q),mapsTo_univ _ _⟩
    | succ k ih =>
      obtain ⟨g,b⟩ := ih
      have t : 0 < min A ((k:ℝ)*(d/2)+aperture) := lt_min a (by positivity)
      have u : 0 < min A ((↑(k+1):ℝ)*(d/2)+aperture) := lt_min a (by positivity)
      let S := g '' ball 0 (min A ((k:ℝ)*(d/2)+aperture))
      have m : Disk (model n) (central H).val (min A ((k:ℝ)*(d/2)+aperture)) g S :=
        ⟨b.origin,b.analytic,b.right,mapsTo_image _ _⟩
      refine step t u ?_ ?_ v m ?_ (fun z _ ↦ (model_analytic _ z).continuousAt.continuousWithinAt)
      · apply min_le_min le_rfl
        push_cast
        linarith only [d₀]
      · rw [← min_add_add_right]
        apply min_le_min (by linarith)
        push_cast
        linarith
      · rintro _ ⟨z,l,rfl⟩
        exact h t (min_le_left _ _) b z (mem_ball_zero_iff.mp l)
  obtain ⟨k,l⟩ := exists_nat_gt (A/(d/2))
  rw [div_lt_iff₀ v] at l
  simpa only [min_eq_left (by linarith : A ≤ (k:ℝ)*(d/2)+aperture)] using i k

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
