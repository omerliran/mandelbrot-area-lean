module

public import MandelbrotArea.SurgeryFlightInteriorExclusion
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
# A common distance between interior strong images and every weak visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightInterior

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
open FlightWindow
variable {u : ℕ}

/-- The distance bound is independent of the time fraction `u`.
Only the threshold classifying a visit as weak depends on the fraction. -/
public theorem excluded (b : 1 ≤ B) (t : 1 ≤ T) (a : 0 < α) (u : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k i j : ℕ} {r R A δ : ℝ},
      Source c k r R A B δ → Interior k j u → 32*α*A ≤ ‖dyn c j‖ →
      x ∈ ball c (R/128) → i ≤ k → ‖critical i c‖ ≤ T*r → ‖dyn c (i+1)‖ ≤ θ →
      α*r^2 ≤ dist (critical (i+1) c) ((quad c)^[j] x) := by
  obtain ⟨θ,p,H⟩ := NearlyNeutral.simultaneous b t a le_rfl u
  refine ⟨θ,p,?_⟩
  intro c x k i j r R A δ Ω m w y l f e
  obtain ⟨q,v,h,J⟩ := H (I:={i}) Ω.returns Ω.shield (Finset.singleton_nonempty i) (by
    intro j g
    obtain rfl := Finset.mem_singleton.mp g
    rw [Ω.final]
    exact ⟨l,f,e⟩)
  have F := J i (Finset.mem_singleton_self _)
  rw [Ω.final] at F
  exact no_access Ω v (m _ v h) le_rfl w y
    (F (mem_closedBall_self (by positivity)))

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
