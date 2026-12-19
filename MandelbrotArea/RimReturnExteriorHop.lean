module

public import MandelbrotArea.RimReturnExteriorCoverage
public import MandelbrotArea.QuadWindowIsolate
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
# Preserving any fixed depth through a relative inverse chart
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

namespace Free
open Lift (Sheet Disk change state_ne stretch_ge scale)
open Lift.Window (available absolute from_sheet steps Tiny inside aperture inner_disk
  disk_same extend_center tiny radius same candidate window)

public theorem hop (a : 1 ≤ A) (t : 0 < ρ) (v : ρ < 1) (u : 0 < T) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, 0 < n →
      Scale c n ‖critical n c‖ A → Contacts.Deep c n L →
      ∃ f : ℂ → ℂ, Sheet (model n) {x | Contacts.Deep x n T} c (ρ*‖model n c‖) f := by
  let K := max (2*A) (A/(1-ρ))
  have b := sub_pos.mpr v
  have e : 0 < 1/2*(1-ρ)/4 := by positivity
  have b₀ : 2*A ≤ K := le_max_left _ _
  have b₁ : A ≤ K*(1-ρ) := (div_le_iff₀ b).mp (le_max_right _ _)
  obtain ⟨L,l,d⟩ := data (K:=K) (by linarith only [b₀,a]) e le_rfl
  refine ⟨max L (Real.exp (2*T)),l.trans (le_max_left _ _),?_⟩
  intro c n h p y
  have q := d h p (fun _ ↦ Lift.scale p v b₀ b₁) (weaker y (le_max_left _ _))
  obtain ⟨g,r⟩ := inverse p q (by norm_num) le_rfl t v
  obtain ⟨f,z⟩ := Lift.Window.to_sheet p t r
  refine ⟨f,z.analytic,?_,z.left,z.right⟩
  intro x hx
  have l : ‖change c n (f x)‖ ≤ ρ := by
    have m₀ := norm_pos_iff.mpr (state_ne p le_rfl)
    rw [change,z.right x hx,div_sub_one (state_ne p le_rfl),norm_div,← dist_eq_norm,
      div_le_iff₀ m₀]
    exact (mem_ball.mp hx).le
  exact retain (fun _ e ↦ stretch_ge (weaker y (le_max_right _ _)) p e)
    u le_rfl (z.range hx) (q.scale _ l)

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
