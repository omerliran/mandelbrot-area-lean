module

public import MandelbrotArea.QuadWindowBridge
public import MandelbrotArea.QuadWindowRay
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
# An inverse through the center and a prescribed point of the small circle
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
public theorem expand (m : 0 < B) (t : Tiny d) (u : 1 ≤ A) (v : 1 ≤ A*d)
    (w : 0 < η) (j : η ≤ 1/2) :
    ∃ T : ℝ, 6000 ≤ T ∧ ∀ {c x : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖model n x‖ = d → Contacts.Deep x n T → reserve x n (4*η) ≤ B →
      ∃ (H : ↑components) (g : ℂ → ℂ), period H = n+1 ∧
        Disk (model n) (central H).val A g univ ∧ g (model n x) = x := by
  obtain ⟨L,l,h⟩ := around m t.pos u v w j
  refine ⟨L,l,?_⟩
  intro c x n s k o a y
  obtain ⟨H,e,q⟩ := t.connect s o (weaker a (by linarith only [l]))
  have b : ‖model n x‖ < aperture := o.trans_lt t.inner_lt
  have agree {r : ℝ} {g : ℂ → ℂ} (z : Disk (model n) (central H).val r g univ)
      (p : d < r) : g (model n x) = x :=
    (disk_same z (inner_disk e) (o.trans_lt p) b).trans q
  have f (r : ℝ) (g : ℂ → ℂ) (_ : 0 < r) (i : r ≤ A)
      (z : Disk (model n) (central H).val r g univ) (w : ℂ) (m : ‖w‖ < r) :
      available n (g w) d := by
    rcases le_total ‖w‖ d with p|p
    · exact inside t.pos t.inner e z m p
    have y₁ := agree z (p.trans_lt m)
    exact h k z o.ge (o.trans_le p) m i (by rwa [y₁]) (by rwa [y₁])
  obtain ⟨g,y⟩ := extend_center t.pos (one_pos.trans_le u) e (fun {r' g'} ↦ f r' g')
  have e₀ := t.inner_lt
  unfold aperture at e₀
  exact ⟨H,g,e,y,agree y (by linarith only [e₀,u])⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
