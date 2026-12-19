module

public import MandelbrotArea.SurgeryFlightCutPartner
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Uniform comparison of arbitrary prefix derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}
open Ramified.Landing.FullPull.Gap
open QuadTransfer.Bands.Test (Budget)
variable {μ ν ι γ : ℝ}
open QuadTransfer.Bands.Test
variable {X : ℝ}
variable {F G : ℂ → ℂ}
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {M₀ : ℂ} {T : ℝ}

/-- At one point of the source disk the transported terminal value has small deficit. -/
@[expose] public def Test (c : ℂ) (k : ℕ) (x : ℂ) (η ε : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ z ∈ ball x η, Flight.deficit (critical k c^2*F (critical k c*z))
    (critical k c^2*((mulAt c (critical k c*z) (k+1))^2*
      F ((quad c)^[k+1] (critical k c*z)))) < ε

public theorem comparison (a₀ : 1 ≤ A) (b₀ : 1 ≤ B) (d : 0 < δ) (p : 0 < η) (u : η ≤ 1) :
    ∃ θ μ : ℝ, 0 < θ ∧ 0 < μ ∧ 128*μ*A ≤ 1 ∧
      ∀ {c x a : ℂ} {k i : ℕ} {r R : ℝ} {b b' : ℕ → ℂ} {ε : ℝ},
      Source c k r R A B δ → η ≤ ‖x‖ → ‖x‖+η ≤ 1/(128*A) → Chain c k b → i ≤ k →
      Chain c i b' → rate c k = a*rate c i →
      4*(cap μ δ+‖a‖*cost c i (μ*r)) < θ^2*π*ε →
      Test c k x η ε (fun z ↦ form c k b z-a*form c i b' z) := by
  obtain ⟨θ,μ,y,m,l,H⟩ := partner a₀ b₀ d p u
  refine ⟨θ,μ,y,m,l,?_⟩
  intro c x a k i r R b b' ε Ω v w g h e f j
  exact H Ω v w g (earlier Ω m l h e) (fun z t ↦ t.eq (window Ω m l) h b') f j

/-- In particular, a stationary model gives a test of the whole rational
differential without a cutoff at either end. -/
public theorem stationary (b₀ : 1 ≤ B) (d : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ {c x : ℂ} {k : ℕ} {b : ℕ → ℂ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      η ≤ ‖x‖ → ‖x‖+η ≤ ρ → Chain c k b → deriv (model k) c = 0 →
      Test c k x η ε (form c k b) := by
  obtain ⟨A,a,V⟩ := FlightWindow.source b₀
  obtain ⟨p,q,_⟩ := FlightWindow.size a
  refine ⟨_,p,q,?_⟩
  intro η f g
  obtain ⟨θ,μ,y,m,l,H⟩ := FlightCut.witness a b₀ d f g
  let ε := |4*cap μ δ|/(θ^2*π)+1
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro c x k b s h w i j G L
  have Ω := V s h w
  have Q := FlightCut.budget Ω m l d G
  rw [G.stationary.mp L] at Q
  refine H Ω i j Q (fun z t ↦ t.eq (window Ω m l) le_rfl b) ?_
  have t : 0 < θ^2*π := by positivity
  unfold ε
  rw [mul_add,mul_div_cancel₀ _ t.ne',mul_one]
  linarith only [le_abs_self (4*cap μ δ),t]

end FlightCut

end
end MandelbrotArea.Periods.Surgery
