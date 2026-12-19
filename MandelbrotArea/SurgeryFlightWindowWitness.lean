module

public import MandelbrotArea.SurgeryFlightWindowTower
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
# Transfer cost sample without terminal separation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightWindow

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}

public theorem witness (b : 1 ≤ B) (d : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k : ℕ} {F : ℂ → ℂ} {X ε : ℝ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      η ≤ ‖x‖ → ‖x‖+η ≤ ρ → Budget c 0 F X → 4*X < θ^2*π*ε →
      ∃ z ∈ ball x η, Flight.deficit (critical k c^2*F (critical k c*z))
       (critical k c^2*((mulAt c (critical k c*z) (k+1))^2*
         F ((quad c)^[k+1] (critical k c*z)))) < ε := by
  obtain ⟨ρ,p,r,H⟩ := FlightWindow.tower b d
  refine ⟨ρ,p,r,?_⟩
  intro η v t
  obtain ⟨θ,e,l,G⟩ := H η v t
  refine ⟨θ,e,?_⟩
  intro c x k F X ε s h y m u g f
  obtain ⟨w,j,Q⟩ := G s h y m u
  obtain ⟨z,a,D⟩ := Flight.witness g (critical_bound s.exceptional_mem.1 0) e
    (s.no_center k) f Q
  exact ⟨z,mem_ball.mpr (by
    linarith only [mem_ball.mp a,mem_ball.mp j,l,dist_triangle z w x]),D⟩

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
