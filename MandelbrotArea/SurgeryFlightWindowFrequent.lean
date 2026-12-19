module

public import MandelbrotArea.SurgeryFlightWindowSample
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
# Uniform transfer samples on recurring scales of every infinitely returning parameter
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

open Rescaling.Span.Powers

@[expose] public def TestAt (c : ℂ) (n : ℕ) (ρ η θ ε : ℝ) : Prop :=
  ∀ {x : ℂ} {F : ℂ → ℂ} {X τ : ℝ}, η ≤ ‖x‖ → ‖x‖+η ≤ ρ →
    Budget c 0 F X → 4*X < θ^2*π*τ →
    ∃ z ∈ ball x η, ∃ y w : ℂ,
      ‖y - (1+model n c*z^2)‖ ≤ ε*‖model n c‖*‖z‖^2 ∧
      ‖w - 2*(model n c*z)‖ ≤ 2*ε*‖model n c*z‖ ∧
      Flight.deficit (critical n c^2*F (critical n c*z))
        (w^2*(critical n c^2*F (critical n c*y))) < τ

public theorem frequent (e : 0 < ε) (j : ε ≤ 1) :
    ∃ B δ ρ : ℝ, 1 ≤ B ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {r : ℝ}, InfiniteReturns c → 0 < r →
          ∃ᶠ k in atTop, ‖critical k c‖ < r ∧ Shielded c k B ∧
            δ ≤ ‖dyn c (k+1)‖ ∧ ‖dyn c (k+1)‖ ≤ B ∧ TestAt c k ρ η θ ε := by
  obtain ⟨_,α,_,p,t,H⟩ := Gap.guided_samples
  have b : 1 ≤ 4*MandelbrotArea.Univalent.stretch (1-α)^2 := by
    linarith only [one_le_pow₀ (Gap.stretch_one p t) (n:=2)]
  have v : 0 < α^3/256 := by positivity
  obtain ⟨ρ,o,w,F⟩ := FlightWindow.sample b v e j
  refine ⟨_,_,ρ,b,v,o,w,?_⟩
  intro η a d
  obtain ⟨θ,h,G⟩ := F η a d
  refine ⟨θ,h,?_⟩
  intro c r s y
  apply (H c s r y).mono
  rintro k ⟨f,n,L,_,q⟩
  have Z : α^3/256 ≤ ‖dyn c (k+1)‖ := by linarith only [q.lower]
  refine ⟨f,q.shielded,Z,q.upper,?_⟩
  intro x F X τ g m q' u
  exact G s q.shielded Z g m q' u

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
