module

public import MandelbrotArea.SurgeryFlightDeltaRoot
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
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
# A transfer test for close critical values and close logarithmic derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightDelta

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open QuadTransfer.Bands.Test.Ratio (drop field)
open scoped Classical

variable {u : ℂ} {b b' : ℕ → ℂ} {d θ η ρ μ ν ι γ X T : ℝ}
variable {F G : ℂ → ℂ}
open Ramified.Landing.FullPull.Gap FlightWindow FlightCut

public theorem velocity_test (a₀ : 1 ≤ A) (b₀ : 1 ≤ B) (p : 0 < δ) (v : 0 < η) (u : η ≤ 1) :
    ∃ θ μ : ℝ, 0 < θ ∧ 0 < μ ∧ 128*μ*A ≤ 1 ∧
      ∀ {c x a : ℂ} {k i j n : ℕ} {r R : ℝ} {b b' : ℕ → ℂ} {ε : ℝ},
      Source c k r R A B δ → η ≤ ‖x‖ → ‖x‖+η ≤ 1/(128*A) → Chain c k b →
      Chain c n b' → i ≤ n → j ≤ n →
      ‖critical i c-critical j c‖ ≤ ‖critical i c‖/2 →
      velocity c i - velocity c j = a*rate c k →
      4*(FlightDelta.cost (‖critical i c-critical j c‖/‖critical i c‖)+
        ‖a‖*FlightCut.cap μ δ) < θ^2*π*ε →
      FlightCut.Test c k x η ε (fun z ↦ field c i z - field c j z - a*form c k b z) := by
  obtain ⟨θ,μ,y,m,l,H⟩ := FlightCut.witness a₀ b₀ p v u
  refine ⟨θ,μ,y,m,l,?_⟩
  intro c x a k i j n r R b b' ε Ω e f h g s t z w j₀
  have D := (FlightDelta.budget g s t z).subtract (FlightCut.budget Ω m l p h) a
  rw [← Prefix.rate_eq h,w,sub_self] at D
  apply H (G:=fun z ↦ field c i z - field c j z - a*form c k b z) Ω e f D _ j₀
  intro y Y
  rw [Y.eq (FlightCut.window Ω m l) le_rfl b]

end FlightDelta

end
end MandelbrotArea.Periods.Surgery
